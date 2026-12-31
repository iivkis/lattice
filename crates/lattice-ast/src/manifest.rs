//! `lat.toml` / `lat.lock` (SPEC §1.2). A self-contained parser for the TOML
//! subset the manifest needs; no external crates.

use crate::core::{
    DOMAIN_CANON, DOMAIN_LOCK_REQ, DOMAIN_PKG_TREE, LOCK_FORMAT, SUPPORTED_EDITIONS,
};
use crate::hash::{domain_hash, Encoder, Hash};
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum TomlValue {
    Str(String),
    Bool(bool),
    Int(i64),
    Float(f64),
    Array(Vec<TomlValue>),
    Table(BTreeMap<String, TomlValue>),
}

impl TomlValue {
    pub fn as_str(&self) -> Option<&str> {
        match self {
            TomlValue::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            TomlValue::Bool(b) => Some(*b),
            _ => None,
        }
    }
    pub fn as_array(&self) -> Option<&[TomlValue]> {
        match self {
            TomlValue::Array(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_table(&self) -> Option<&BTreeMap<String, TomlValue>> {
        match self {
            TomlValue::Table(t) => Some(t),
            _ => None,
        }
    }
    pub fn strings(&self) -> Vec<String> {
        self.as_array()
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default()
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Toml {
    pub root: BTreeMap<String, TomlValue>,
}

#[derive(Clone, Debug)]
pub struct TomlError {
    pub line: usize,
    pub message: String,
}

impl fmt::Display for TomlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl Toml {
    pub fn parse(text: &str) -> Result<Toml, TomlError> {
        let mut root: BTreeMap<String, TomlValue> = BTreeMap::new();
        let mut current: Vec<String> = Vec::new();
        for (lineno, raw) in text.lines().enumerate() {
            let line = strip_comment(raw).trim().to_string();
            if line.is_empty() {
                continue;
            }
            if let Some(rest) = line.strip_prefix('[') {
                let rest = rest.trim_end();
                let name = rest
                    .strip_suffix(']')
                    .ok_or_else(|| TomlError {
                        line: lineno + 1,
                        message: "unterminated table header".into(),
                    })?
                    .trim();
                current = name.split('.').map(|s| s.trim().to_string()).collect();
                let mut t = &mut root;
                for (i, seg) in current.iter().enumerate() {
                    if i + 1 == current.len() && t.contains_key(seg) {
                        return Err(TomlError {
                            line: lineno + 1,
                            message: format!("duplicate table `[{name}]`"),
                        });
                    }
                    let entry = t
                        .entry(seg.clone())
                        .or_insert_with(|| TomlValue::Table(BTreeMap::new()));
                    if !matches!(entry, TomlValue::Table(_)) {
                        *entry = TomlValue::Table(BTreeMap::new());
                    }
                    t = match entry {
                        TomlValue::Table(m) => m,
                        _ => unreachable!(),
                    };
                }
                continue;
            }
            let eq = line.find('=').ok_or_else(|| TomlError {
                line: lineno + 1,
                message: format!("expected `key = value`, found `{line}`"),
            })?;
            let key = line[..eq].trim().trim_matches('"').to_string();
            let val_src = line[eq + 1..].trim();
            let (value, consumed) = parse_value(val_src).map_err(|m| TomlError {
                line: lineno + 1,
                message: m,
            })?;
            if !val_src[consumed..].trim().is_empty() {
                return Err(TomlError {
                    line: lineno + 1,
                    message: format!(
                        "trailing characters after value: `{}`",
                        &val_src[consumed..]
                    ),
                });
            }
            let mut t = &mut root;
            for seg in &current {
                let entry = t
                    .entry(seg.clone())
                    .or_insert_with(|| TomlValue::Table(BTreeMap::new()));
                t = match entry {
                    TomlValue::Table(m) => m,
                    _ => {
                        return Err(TomlError {
                            line: lineno + 1,
                            message: "path collision".into(),
                        })
                    }
                };
            }
            if t.contains_key(&key) {
                return Err(TomlError {
                    line: lineno + 1,
                    message: format!("duplicate key `{key}`"),
                });
            }
            t.insert(key, value);
        }
        Ok(Toml { root })
    }

    pub fn get(&self, section: &str, key: &str) -> Option<&TomlValue> {
        self.root
            .get(section)
            .and_then(|s| s.as_table())
            .and_then(|t| t.get(key))
    }

    pub fn section(&self, section: &str) -> Option<&BTreeMap<String, TomlValue>> {
        self.root.get(section).and_then(|s| s.as_table())
    }

    pub fn str(&self, section: &str, key: &str) -> Option<String> {
        self.get(section, key)
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
    }

    pub fn int(&self, section: &str, key: &str) -> Option<i64> {
        match self.get(section, key) {
            Some(TomlValue::Int(i)) => Some(*i),
            Some(TomlValue::Str(s)) => s.parse().ok(),
            _ => None,
        }
    }

    pub fn bool_val(&self, section: &str, key: &str) -> Option<bool> {
        self.get(section, key).and_then(|v| v.as_bool())
    }

    pub fn array(&self, section: &str, key: &str) -> Vec<String> {
        self.get(section, key)
            .map(|v| v.strings())
            .unwrap_or_default()
    }
}

fn strip_comment(s: &str) -> &str {
    let mut in_str = false;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => in_str = !in_str,
            b'#' if !in_str => return &s[..i],
            _ => {}
        }
        i += 1;
    }
    s
}

fn parse_value(s: &str) -> Result<(TomlValue, usize), String> {
    let s_trim = s;
    let bytes = s_trim.as_bytes();
    if bytes.is_empty() {
        return Err("missing value".into());
    }
    match bytes[0] {
        b'"' => {
            let mut out = String::new();
            let mut i = 1;
            while i < bytes.len() {
                match bytes[i] {
                    b'\\' => {
                        i += 1;
                        if i >= bytes.len() {
                            return Err("unterminated escape".into());
                        }
                        match bytes[i] {
                            b'n' => out.push('\n'),
                            b't' => out.push('\t'),
                            b'r' => out.push('\r'),
                            b'"' => out.push('"'),
                            b'\\' => out.push('\\'),
                            c => out.push(c as char),
                        }
                        i += 1;
                    }
                    b'"' => return Ok((TomlValue::Str(out), i + 1)),
                    c => {
                        out.push(c as char);
                        i += 1;
                    }
                }
            }
            Err("unterminated string".into())
        }
        b'[' => {
            let mut items = Vec::new();
            let mut i = 1;
            loop {
                while i < bytes.len() && (bytes[i] as char).is_whitespace() {
                    i += 1;
                }
                if i >= bytes.len() {
                    return Err("unterminated array".into());
                }
                if bytes[i] == b']' {
                    return Ok((TomlValue::Array(items), i + 1));
                }
                let (v, used) = parse_value(&s_trim[i..])?;
                items.push(v);
                i += used;
                while i < bytes.len() && (bytes[i] as char).is_whitespace() {
                    i += 1;
                }
                if i < bytes.len() && bytes[i] == b',' {
                    i += 1;
                }
            }
        }
        b'{' => {
            let end = s_trim.find('}').ok_or("unterminated inline table")?;
            let inner = &s_trim[1..end];
            let mut map = BTreeMap::new();
            for part in split_top_level(inner, ',') {
                let part = part.trim();
                if part.is_empty() {
                    continue;
                }
                let eq = part.find('=').ok_or("inline table entry without `=`")?;
                let k = part[..eq].trim().trim_matches('"').to_string();
                let (v, _) = parse_value(part[eq + 1..].trim())?;
                map.insert(k, v);
            }
            Ok((TomlValue::Table(map), end + 1))
        }
        _ => {
            let end = s_trim
                .find(|c: char| c == ',' || c == ']' || c.is_whitespace())
                .unwrap_or(s_trim.len());
            let tok = &s_trim[..end];
            let v = match tok {
                "true" => TomlValue::Bool(true),
                "false" => TomlValue::Bool(false),
                _ => {
                    if let Ok(i) = tok.parse::<i64>() {
                        TomlValue::Int(i)
                    } else if let Ok(f) = tok.parse::<f64>() {
                        TomlValue::Float(f)
                    } else {
                        return Err(format!("invalid value `{tok}`"));
                    }
                }
            };
            Ok((v, end))
        }
    }
}

fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let mut in_str = false;
    for (i, c) in s.char_indices() {
        match c {
            '"' => in_str = !in_str,
            '{' | '[' if !in_str => depth += 1,
            '}' | ']' if !in_str => depth -= 1,
            c if c == sep && depth == 0 && !in_str => {
                out.push(&s[start..i]);
                start = i + c.len_utf8();
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
    out
}

// ---------------------------------------------------------------------------
// Manifest model
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum PackageKind {
    #[default]
    Bin,
    Lib,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum ArchRole {
    #[default]
    App,
    Driver,
    Std,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum QualityProfile {
    #[default]
    Strict,
    Standard,
}

impl QualityProfile {
    pub fn name(self) -> &'static str {
        match self {
            QualityProfile::Strict => "strict",
            QualityProfile::Standard => "standard",
        }
    }
}

/// `[quality] providers`: how strictly a root must name a provider for every
/// capability kind it transitively needs (`docs/design/TESTABILITY.md` §2 rules 4
/// and 6, SPEC §4.4). `open` is the clause checked at every root and nothing
/// more — a kind may still be reached with a real `&Cap[k]` token. `strict`
/// rejects a root (`E3005/UNPROVIDED`) whose transitive needs include a kind
/// it does not provide, and a provider trait whose methods declare no `cost`
/// (the contract a caller budgets against is then not validated, §4.7). It
/// is a property of the package, never of the command line (§8): a flag could
/// relax it per invocation, which is the relaxation §15.2 forbids.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum ProvidersMode {
    /// The clause is checked; unprovided kinds may be reached with a token.
    #[default]
    Open,
    /// Every transitively needed kind must be provided at the root.
    Strict,
}

impl ProvidersMode {
    pub fn name(self) -> &'static str {
        match self {
            ProvidersMode::Open => "open",
            ProvidersMode::Strict => "strict",
        }
    }
}

/// `[quality] fp`: the floating-point contract an artifact is built under
/// (§11.3).
///
/// `strict` is the default and the only mode §11.3 calls conformance; `fast`
/// trades exactness for the declared error bounds of §11.3 (`contract fast +
/// reassoc nsz`). It is a *property of the package*, never of the command line:
/// §10 says quality is policy declared in the manifest, and §11.3's two modes
/// change what the artifact computes, so a flag would make ``lat build`` mean
/// two different programs for the same source tree (D-84).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum FpContract {
    #[default]
    Strict,
    Fast,
}

impl FpContract {
    pub fn name(self) -> &'static str {
        match self {
            FpContract::Strict => "strict",
            FpContract::Fast => "fast",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Executor {
    #[default]
    Multi,
    Single,
}

impl Executor {
    pub fn name(self) -> &'static str {
        match self {
            Executor::Multi => "multi",
            Executor::Single => "single",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum BuildMod {
    #[default]
    Cache,
    Vendor,
}

impl BuildMod {
    pub fn name(self) -> &'static str {
        match self {
            BuildMod::Cache => "cache",
            BuildMod::Vendor => "vendor",
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Manifest {
    /// Module path (§1.3.1); defaults to `name` for local roots.
    pub module: String,
    pub name: String,
    pub version: String,
    /// Required in every manifest; `3.0.6` in single-file mode (§1.2).
    pub edition: String,
    pub kind: PackageKind,
    pub entry: String,
    pub role: ArchRole,
    pub layers: Vec<String>,
    pub profile: QualityProfile,
    /// `[quality] fp`: `strict` (default) or `fast` (§11.3, D-84).
    pub fp: FpContract,
    /// `[quality] type_budget`: the token budget of §8 `E7014/TYPE_BLOAT`
    /// (`docs/design/TYPES.md` §3 B). A package that raises it is declaring that it
    /// accepts type text a reader has to parse rather than read.
    pub type_budget: usize,
    /// `[quality] providers`: `open` (default) or `strict` — see
    /// [`ProvidersMode`].
    pub providers: ProvidersMode,
    pub executor: Executor,
    pub deterministic: bool,
    pub capabilities: Vec<String>,
    pub budget_steps: u64,
    /// `[solver] local_context`: how many facts one obligation may be built
    /// over. An obligation whose neighbourhood is larger is refused with the
    /// place to split it, instead of being searched (D-72).
    pub local_context: usize,
    pub build_mod: BuildMod,
    /// `(module path, exact version, path override)` (§1.2).
    pub dependencies: Vec<(String, String, Option<String>)>,
    /// Root-only `[replace]` entries: `(module, path|module@version)` (§1.3.6).
    pub replace: Vec<(String, String)>,
    /// `[retract]` entries: `(version, reason)` (§1.3.2).
    pub retract: Vec<(String, String)>,
    pub raw: Toml,
}

/// Default `[solver] local_context`: how many facts one obligation may be built
/// over before it is refused as non-local (D-72).
///
/// Sixty-four is twice the largest neighbourhood any fixture in this repository
/// builds (the bound fragment attaches forty), so the budget does not fire on
/// ordinary code — it fires on an obligation whose proof would have to read a
/// stretch of the program. A project that wants a tighter discipline sets
/// `[solver] local_context` in its manifest; a project that raises it is
/// declaring that it accepts obligations that are not local.
///
/// The number is a *budget*, not a heuristic: the obligation pipeline already
/// attaches only the cone of influence of the goal (D-68), so a neighbourhood
/// this large is not "a big function" — it is a goal whose proof would have to
/// read a stretch of the program, which is what §3.3 of `docs/design/DIRECTION.md`
/// calls a defect of the obligation rather than a hard program.
pub const DEFAULT_LOCAL_CONTEXT: usize = 64;

/// Default `[quality] type_budget`: the token budget of §8 `E7014/TYPE_BLOAT`
/// (`docs/design/TYPES.md` §3 B).
///
/// Twenty-four tokens is twice what a signature carries before the reader starts
/// parsing instead of reading: the longest composite this repository writes is
/// 17 tokens (`Result[Option[(own K, own V)], Self::Error]`, `stdlib/core/ser.lat`,
/// measured over `corpus/` and `stdlib/` with `typeform::findings`), and the one
/// that repeats most (`Result[(), Self::Error]`, 8 tokens) is not a budget
/// problem at all — it is a *repeat* problem, which is the other half of `E7014`.
/// The number lives in the manifest so a package can raise it and be seen doing
/// so.
pub const TYPE_BUDGET: usize = 24;

/// §1.2 closed manifest schemas; an unknown field is `E1002/MANIFEST_UNKNOWN_FIELD`.
const SECTIONS: &[&str] = &[
    "package",
    "arch",
    "quality",
    "runtime",
    "solver",
    "capabilities",
    "build",
    "dependencies",
    "replace",
    "retract",
];
const FIELDS: &[(&str, &[&str])] = &[
    (
        "package",
        &["module", "name", "version", "edition", "kind", "entry"],
    ),
    ("arch", &["role", "layers"]),
    ("quality", &["profile", "fp", "type_budget", "providers"]),
    ("runtime", &["executor", "deterministic"]),
    ("solver", &["budget_steps", "local_context"]),
    ("capabilities", &["allowed"]),
    ("build", &["mod"]),
];

fn err(line: usize, msg: impl Into<String>) -> TomlError {
    TomlError {
        line,
        message: msg.into(),
    }
}

/// §1.3.1 module path grammar: lowercase ASCII segments, no empty/`.`/`..`,
/// optional trailing `/vN` with N >= 2 and no leading zeros.
pub fn valid_module_path(path: &str) -> bool {
    let parts: Vec<&str> = path.split('/').collect();
    if parts.is_empty() {
        return false;
    }
    for (i, seg) in parts.iter().enumerate() {
        if seg.is_empty() || *seg == "." || *seg == ".." {
            return false;
        }
        let mut chars = seg.chars();
        match chars.next() {
            Some(c) if c.is_ascii_lowercase() || c.is_ascii_digit() => {}
            _ => return false,
        }
        if !chars.all(|c| {
            c.is_ascii_lowercase() || c.is_ascii_digit() || matches!(c, '.' | '_' | '~' | '-')
        }) {
            return false;
        }
        if i + 1 == parts.len() && seg.starts_with('v') && seg.len() >= 2 {
            let n = &seg[1..];
            // A major suffix vN with N >= 2 and no leading zeros.
            if n.chars().all(|c| c.is_ascii_digit())
                && !n.starts_with('0')
                && n.parse::<u32>().ok().map(|k| k >= 2).unwrap_or(false)
            {
                // Valid major suffix; handled by callers for version-major checks.
            }
        }
    }
    true
}

/// §1.3.2 exact version or pseudo-version string.
pub fn valid_version(v: &str) -> bool {
    let core = v.split('+').next().unwrap_or(v);
    let core = core.split('-').next().unwrap_or(core);
    let Some(rest) = core.strip_prefix('v') else {
        return false;
    };
    let mut parts = rest.split('.');
    let Some(maj) = parts.next() else {
        return false;
    };
    let Some(min) = parts.next() else {
        return false;
    };
    let Some(pat) = parts.next() else {
        return false;
    };
    if parts.next().is_some() {
        return false;
    }
    [maj, min, pat]
        .iter()
        .all(|s| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit()))
}

impl Manifest {
    /// The single-file mode of §1.2: normative defaults, `name = "single_file"`
    /// when no target name exists, no lock, no external modules.
    pub fn default_for(name: &str) -> Manifest {
        Manifest {
            module: name.to_string(),
            name: name.to_string(),
            version: "0.1.0".to_string(),
            edition: "3.0.6".to_string(),
            kind: PackageKind::Bin,
            entry: "src/main.lat".to_string(),
            role: ArchRole::App,
            layers: vec![],
            profile: QualityProfile::Strict,
            fp: FpContract::Strict,
            type_budget: TYPE_BUDGET,
            providers: ProvidersMode::Open,
            executor: Executor::Multi,
            deterministic: false,
            capabilities: vec![],
            budget_steps: 20_000,
            local_context: DEFAULT_LOCAL_CONTEXT,
            build_mod: BuildMod::Cache,
            dependencies: vec![],
            replace: vec![],
            retract: vec![],
            raw: Toml::default(),
        }
    }

    /// Parse and validate a manifest against the closed §1.2 schema.
    /// Required fields missing or invalid → `E1002/MANIFEST_FIELD`;
    /// unknown fields → `E1002/MANIFEST_UNKNOWN_FIELD`; duplicate keys → `E1002`.
    pub fn parse(text: &str) -> Result<Manifest, TomlError> {
        let toml = Toml::parse(text)?;
        for sec in toml.root.keys() {
            if !SECTIONS.contains(&sec.as_str()) {
                return Err(err(
                    0,
                    format!("unknown manifest section `[{sec}]` (MANIFEST_UNKNOWN_FIELD)"),
                ));
            }
        }
        for (sec, allowed) in FIELDS {
            if let Some(table) = toml.section(sec) {
                for key in table.keys() {
                    if !allowed.contains(&key.as_str()) {
                        return Err(err(
                            0,
                            format!("unknown field `{sec}.{key}` (MANIFEST_UNKNOWN_FIELD)"),
                        ));
                    }
                }
            }
        }
        let Some(name) = toml.str("package", "name") else {
            return Err(err(
                0,
                "required field `package.name` is missing (MANIFEST_FIELD)",
            ));
        };
        if name.is_empty() {
            return Err(err(0, "`package.name` must not be empty (MANIFEST_FIELD)"));
        }
        let Some(edition) = toml.str("package", "edition") else {
            return Err(err(
                0,
                "required field `package.edition` is missing (MANIFEST_FIELD)",
            ));
        };
        if !SUPPORTED_EDITIONS.contains(&edition.as_str()) {
            return Err(err(
                0,
                format!(
                    "unsupported edition `{edition}` (expected one of {}) (MANIFEST_FIELD)",
                    SUPPORTED_EDITIONS.join(", ")
                ),
            ));
        }
        // `kind` defaults to `bin` if `package.entry` is present, else `lib` (§1.2).
        let has_entry = toml.str("package", "entry").is_some();
        let mut m = Manifest::default_for(&name);
        m.edition = edition;
        m.kind = if has_entry {
            PackageKind::Bin
        } else {
            PackageKind::Lib
        };
        m.module = toml
            .str("package", "module")
            .unwrap_or_else(|| name.clone());
        if !valid_module_path(&m.module) {
            return Err(err(
                0,
                format!("invalid module path `{}` (MANIFEST_FIELD)", m.module),
            ));
        }
        if let Some(v) = toml.str("package", "version") {
            if !valid_version(&v) && !valid_version(&format!("v{v}")) {
                return Err(err(
                    0,
                    format!("invalid semver version `{v}` (MANIFEST_FIELD)"),
                ));
            }
            m.version = v;
        }
        if let Some(v) = toml.str("package", "kind") {
            m.kind = match v.as_str() {
                "bin" => PackageKind::Bin,
                "lib" => PackageKind::Lib,
                other => {
                    return Err(err(
                        0,
                        format!("kind must be \"bin\" or \"lib\", found \"{other}\""),
                    ))
                }
            };
        }
        if let Some(v) = toml.str("package", "entry") {
            m.entry = v;
        }
        if let Some(v) = toml.str("arch", "role") {
            m.role =
                match v.as_str() {
                    "app" => ArchRole::App,
                    "driver" => ArchRole::Driver,
                    "std" => return Err(err(
                        0,
                        "arch.role \"std\" is reserved for the bundled toolchain (MANIFEST_FIELD)",
                    )),
                    other => {
                        return Err(err(
                            0,
                            format!("role must be app|driver, found \"{other}\""),
                        ))
                    }
                };
        }
        m.layers = toml.array("arch", "layers");
        if let Some(v) = toml.str("quality", "profile") {
            m.profile =
                match v.as_str() {
                    "strict" => QualityProfile::Strict,
                    "standard" => QualityProfile::Standard,
                    "off" => return Err(err(
                        0,
                        "profile \"off\" is not valid (§8, R-11); use \"strict\" or \"standard\"",
                    )),
                    other => return Err(err(0, format!("unknown profile \"{other}\""))),
                };
        }
        if let Some(v) = toml.int("quality", "type_budget") {
            if v < 1 {
                return Err(err(
                    0,
                    format!("type_budget must be a positive integer, found {v} (MANIFEST_FIELD)"),
                ));
            }
            m.type_budget = v as usize;
        }
        if let Some(v) = toml.str("quality", "fp") {
            m.fp = match v.as_str() {
                "strict" => FpContract::Strict,
                "fast" => FpContract::Fast,
                other => {
                    return Err(err(
                        0,
                        format!("fp must be strict|fast, found \"{other}\" (MANIFEST_FIELD)"),
                    ))
                }
            };
        }
        if let Some(v) = toml.str("quality", "providers") {
            m.providers = match v.as_str() {
                "open" => ProvidersMode::Open,
                "strict" => ProvidersMode::Strict,
                other => {
                    return Err(err(
                        0,
                        format!(
                            "providers must be open|strict, found \"{other}\" (MANIFEST_FIELD)"
                        ),
                    ))
                }
            };
        }
        if let Some(v) = toml.str("runtime", "executor") {
            m.executor = match v.as_str() {
                "multi" => Executor::Multi,
                "single" => Executor::Single,
                other => {
                    return Err(err(
                        0,
                        format!("executor must be multi|single, found \"{other}\""),
                    ))
                }
            };
        }
        if let Some(v) = toml.bool_val("runtime", "deterministic") {
            m.deterministic = v;
        }
        if let Some(v) = toml.int("solver", "budget_steps") {
            if v <= 0 {
                return Err(err(0, format!("budget_steps must be positive, found {v}")));
            }
            m.budget_steps = v as u64;
        }
        if let Some(v) = toml.int("solver", "local_context") {
            if v <= 0 {
                return Err(err(0, format!("local_context must be positive, found {v}")));
            }
            m.local_context = v as usize;
        }
        if toml.get("capabilities", "allowed").is_some() {
            m.capabilities = toml.array("capabilities", "allowed");
        }
        if let Some(v) = toml.str("build", "mod") {
            m.build_mod = match v.as_str() {
                "cache" => BuildMod::Cache,
                "vendor" => BuildMod::Vendor,
                other => {
                    return Err(err(
                        0,
                        format!("build.mod must be cache|vendor, found \"{other}\""),
                    ))
                }
            };
        }
        if let Some(deps) = toml.section("dependencies") {
            for (k, v) in deps {
                if !valid_module_path(k) {
                    return Err(err(
                        0,
                        format!("invalid dependency module path `{k}` (MANIFEST_FIELD)"),
                    ));
                }
                match v {
                    TomlValue::Str(s) => {
                        if !valid_version(s) {
                            return Err(err(0, format!("dependency `{k}` needs an exact version (vMAJOR.MINOR.PATCH), found `{s}` (MANIFEST_FIELD)")));
                        }
                        m.dependencies.push((k.clone(), s.clone(), None));
                    }
                    TomlValue::Table(t) => {
                        let Some(path) = t.get("path").and_then(|x| x.as_str()) else {
                            return Err(err(0, format!("dependency `{k}` needs an exact version or a root path override (MANIFEST_FIELD)")));
                        };
                        let ver = t
                            .get("version")
                            .and_then(|x| x.as_str())
                            .unwrap_or("v0.0.0")
                            .to_string();
                        m.dependencies
                            .push((k.clone(), ver, Some(path.to_string())));
                    }
                    _ => return Err(err(0, format!("invalid dependency `{k}` (MANIFEST_FIELD)"))),
                }
            }
        }
        if let Some(rep) = toml.section("replace") {
            for (k, v) in rep {
                let target = match v {
                    TomlValue::Table(t) => {
                        if let Some(path) = t.get("path").and_then(|x| x.as_str()) {
                            path.to_string()
                        } else if let (Some(module), Some(version)) = (
                            t.get("module").and_then(|x| x.as_str()),
                            t.get("version").and_then(|x| x.as_str()),
                        ) {
                            format!("{module}@{version}")
                        } else {
                            String::new()
                        }
                    }
                    _ => {
                        return Err(err(
                            0,
                            format!(
                                "invalid replace `{k}`: expected an inline table (MANIFEST_FIELD)"
                            ),
                        ))
                    }
                };
                if target.is_empty()
                    || (!target.starts_with('/')
                        && !target.starts_with('.')
                        && !target.contains('@'))
                {
                    return Err(err(
                        0,
                        format!(
                            "replace `{k}` must be a path or `module@version` (MANIFEST_FIELD)"
                        ),
                    ));
                }
                m.replace.push((k.clone(), target));
            }
        }
        if let Some(ret) = toml.section("retract") {
            for (k, v) in ret {
                if !valid_version(k) {
                    return Err(err(
                        0,
                        format!("invalid retracted version `{k}` (MANIFEST_FIELD)"),
                    ));
                }
                m.retract
                    .push((k.clone(), v.as_str().unwrap_or("").to_string()));
            }
        }
        m.raw = toml;
        Ok(m)
    }

    /// `#H` over `[dependencies]` + `[replace]` under `DOMAIN_LOCK_REQ` (§1.3.7).
    pub fn requirements_fingerprint(&self) -> Hash {
        let mut e = Encoder::new();
        e.u32(self.dependencies.len() as u32);
        for (n, v, p) in &self.dependencies {
            e.str(n);
            e.str(v);
            e.str(p.as_deref().unwrap_or(""));
        }
        e.u32(self.replace.len() as u32);
        for (n, t) in &self.replace {
            e.str(n);
            e.str(t);
        }
        e.str(self.profile.name());
        e.str(self.fp.name());
        e.u64(self.type_budget as u64);
        e.u8(match self.providers {
            ProvidersMode::Open => 0,
            ProvidersMode::Strict => 1,
        });
        domain_hash(DOMAIN_LOCK_REQ, &e.finish())
    }

    /// `[arch]`, `[quality]`, `[runtime]`, `[solver]`, `[capabilities]` and
    /// `[dependencies]`/`[replace]` participate in `canonical_hash` (§1.2).
    pub fn canonical_hash(&self) -> Hash {
        let mut e = Encoder::new();
        e.tag(0x50);
        e.str(&self.module);
        e.str(&self.name);
        e.str(&self.version);
        e.str(&self.edition);
        e.u8(match self.kind {
            PackageKind::Bin => 0,
            PackageKind::Lib => 1,
        });
        e.str(&self.entry);
        e.u8(match self.role {
            ArchRole::App => 0,
            ArchRole::Driver => 1,
            ArchRole::Std => 2,
        });
        e.u32(self.layers.len() as u32);
        for l in &self.layers {
            e.str(l);
        }
        e.str(self.profile.name());
        e.str(self.fp.name());
        e.u64(self.type_budget as u64);
        e.u8(match self.providers {
            ProvidersMode::Open => 0,
            ProvidersMode::Strict => 1,
        });
        e.u8(match self.executor {
            Executor::Multi => 0,
            Executor::Single => 1,
        });
        e.bool(self.deterministic);
        e.u32(self.capabilities.len() as u32);
        for c in &self.capabilities {
            e.str(c);
        }
        e.u64(self.budget_steps);
        e.u64(self.local_context as u64);
        for (n, v, p) in &self.dependencies {
            e.str(n);
            e.str(v);
            e.str(p.as_deref().unwrap_or(""));
        }
        for (n, t) in &self.replace {
            e.str(n);
            e.str(t);
        }
        domain_hash(DOMAIN_CANON, &e.finish())
    }
}

// ---------------------------------------------------------------------------
// Lockfile (`lat.lock`, §1.3.7) and package tree hashing
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Default, PartialEq)]
pub struct LockModule {
    pub path: String,
    pub version: String,
    pub commit: String,
    pub tree: String,
    pub origin: String,
    /// Local source directory for `origin = "path"`. It is relative to the
    /// root package when possible; remote modules use an empty `None`.
    pub local_path: Option<String>,
    pub indirect: bool,
    pub graph_only: bool,
    pub requires: Vec<(String, String)>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Lock {
    pub format: u32,
    pub edition: String,
    pub stdlib_tree: String,
    pub fingerprint: String,
    pub modules: Vec<LockModule>,
}

impl std::fmt::Display for Lock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.render())
    }
}

impl Lock {
    /// Parse the deterministic `lat.lock` format (§1.3.7).
    pub fn parse(text: &str) -> Result<Lock, TomlError> {
        // The header (`format`, `[toolchain]`, `[requirements]`) is ordinary
        // TOML. The repeated `[[modules]]` tables are read by the loop below,
        // so they are kept out of the generic parse.
        let head = match text.find("[[modules]]") {
            Some(i) => &text[..i],
            None => text,
        };
        let t = Toml::parse(head)?;
        let mut l = Lock {
            format: t
                .root
                .get("format")
                .and_then(|v| match v {
                    TomlValue::Int(i) => Some(*i as u32),
                    _ => None,
                })
                .unwrap_or(0),
            edition: t.str("toolchain", "edition").unwrap_or_default(),
            stdlib_tree: t.str("toolchain", "stdlib_tree").unwrap_or_default(),
            fingerprint: t.str("requirements", "fingerprint").unwrap_or_default(),
            modules: Vec::new(),
        };
        if l.format != LOCK_FORMAT {
            return Err(err(
                0,
                format!(
                    "unsupported lock format {} (expected {LOCK_FORMAT})",
                    l.format
                ),
            ));
        }
        // `[[modules]]` / `[[modules.requires]]` blocks, in order.
        let mut cur: Option<usize> = None;
        let mut in_requires = false;
        for (lineno, raw) in text.lines().enumerate() {
            let line = strip_comment(raw).trim();
            if line.is_empty() {
                continue;
            }
            if line == "[[modules]]" {
                l.modules.push(LockModule::default());
                cur = Some(l.modules.len() - 1);
                in_requires = false;
                continue;
            }
            if line == "[[modules.requires]]" {
                in_requires = true;
                continue;
            }
            if line.starts_with('[') {
                in_requires = false;
                continue;
            }
            let Some(eq) = line.find('=') else { continue };
            let (k, v) = (line[..eq].trim(), line[eq + 1..].trim());
            let val = v.trim_matches('"').to_string();
            if in_requires {
                if let Some(idx) = cur {
                    if k == "path" || k == "version" {
                        let req = l.modules[idx].requires.last_mut();
                        match (k, req) {
                            ("path", Some(r)) => r.0 = val,
                            ("version", Some(r)) => r.1 = val,
                            _ if k == "path" => l.modules[idx].requires.push((val, String::new())),
                            _ => {}
                        }
                    }
                }
                continue;
            }
            let Some(idx) = cur else { continue };
            let m = &mut l.modules[idx];
            match k {
                "path" => m.path = val,
                "version" => m.version = val,
                "commit" => m.commit = val,
                "tree" => m.tree = val,
                "origin" => m.origin = val,
                "local_path" => m.local_path = Some(val),
                "indirect" => m.indirect = val == "true",
                "graph_only" => m.graph_only = val == "true",
                _ => {}
            }
            let _ = lineno;
        }
        Ok(l)
    }

    /// Deterministic, sorted, LF-terminated rendering (§1.3.7).
    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str("# generated by lat; do not edit\n");
        out.push_str(&format!("format = {}\n\n", self.format));
        out.push_str("[toolchain]\n");
        out.push_str(&format!("edition = \"{}\"\n", self.edition));
        out.push_str(&format!("stdlib_tree = \"{}\"\n\n", self.stdlib_tree));
        out.push_str("[requirements]\n");
        out.push_str(&format!("fingerprint = \"{}\"\n", self.fingerprint));
        let mut sorted = self.modules.clone();
        sorted.sort_by_key(|m| m.path.clone());
        for m in &sorted {
            out.push_str("\n[[modules]]\n");
            out.push_str(&format!("path = \"{}\"\n", m.path));
            out.push_str(&format!("version = \"{}\"\n", m.version));
            if !m.commit.is_empty() {
                out.push_str(&format!("commit = \"{}\"\n", m.commit));
            }
            out.push_str(&format!("tree = \"{}\"\n", m.tree));
            out.push_str(&format!("origin = \"{}\"\n", m.origin));
            if let Some(path) = &m.local_path {
                out.push_str(&format!("local_path = \"{}\"\n", path));
            }
            out.push_str(&format!("indirect = {}\n", m.indirect));
            out.push_str(&format!("graph_only = {}\n", m.graph_only));
            let mut reqs = m.requires.clone();
            reqs.sort_by(|a, b| a.0.cmp(&b.0));
            for (p, v) in &reqs {
                out.push_str("\n[[modules.requires]]\n");
                out.push_str(&format!("path = \"{}\"\n", p));
                out.push_str(&format!("version = \"{}\"\n", v));
            }
        }
        out
    }
}

/// `SHA-256(DOMAIN_PKG_TREE ‖ u64le(count) ‖ entries…)` over a module tree
/// (§1.3.7). Nested modules, `.git`, `vendor`, `target` and dot-directories are
/// excluded; symlinks anywhere are refused (`E1006/PACKAGE_SYMLINK`).
pub fn pkg_tree_hash(root: &std::path::Path) -> Result<Hash, String> {
    let mut files = package_files(root)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));
    let mut e = Encoder::new();
    e.u64(files.len() as u64);
    for (rel, full) in &files {
        let bytes =
            std::fs::read(full).map_err(|x| format!("cannot read `{}`: {x}", full.display()))?;
        e.u64(rel.len() as u64);
        e.str(rel);
        e.u64(bytes.len() as u64);
        e.bytes(&bytes);
        // 0x66 = regular file, 0x78 = executable.
        #[cfg(unix)]
        let mode = {
            use std::os::unix::fs::PermissionsExt;
            if std::fs::metadata(full)
                .map(|m| m.permissions().mode() & 0o111 != 0)
                .unwrap_or(false)
            {
                0x78u8
            } else {
                0x66u8
            }
        };
        #[cfg(not(unix))]
        let mode = 0x66u8;
        e.u8(mode);
    }
    Ok(domain_hash(DOMAIN_PKG_TREE, &e.finish()))
}

/// The files of a package tree, as `(relative path with '/', absolute path)`,
/// in the same selection `pkg_tree_hash` hashes (§1.3.7). Used by the package
/// manager to copy exactly what the hash covers.
pub fn package_files(root: &std::path::Path) -> Result<Vec<(String, std::path::PathBuf)>, String> {
    let mut files = Vec::new();
    collect_tree(root, root, &mut files)?;
    Ok(files)
}

fn collect_tree(
    root: &std::path::Path,
    dir: &std::path::Path,
    out: &mut Vec<(String, std::path::PathBuf)>,
) -> Result<(), String> {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .map_err(|e| format!("cannot read `{}`: {e}", dir.display()))?
        .filter_map(|r| r.ok())
        .map(|e| (e.file_name().to_string_lossy().to_string(), e.path()))
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, path) in entries {
        let meta = std::fs::symlink_metadata(&path)
            .map_err(|e| format!("cannot stat `{}`: {e}", path.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "symlink in package tree: `{}` (PACKAGE_SYMLINK)",
                path.display()
            ));
        }
        if name.starts_with('.') || name == "target" || name == "vendor" {
            continue;
        }
        if meta.is_dir() {
            // A nested `lat.toml` is a module boundary (§1.3.4).
            if path.join("lat.toml").is_file() {
                continue;
            }
            collect_tree(root, &path, out)?;
        } else if meta.is_file() {
            let rel = path
                .strip_prefix(root)
                .map_err(|e| e.to_string())?
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, path));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_reference_manifest() {
        let src = r##"
[package]
module  = "github.com/example/notes_api"
name    = "notes_api"
version = "0.1.0"
edition = "3.0.6"
kind    = "bin"
entry   = "src/main.lat"

[arch]
role    = "app"
layers  = ["sql", "net"]

[quality]
profile = "strict"

[runtime]
executor = "multi"
deterministic = false

[solver]
budget_steps = 20000

[capabilities]
allowed = ["sql", "net", "crypto", "env", "clock", "stdio"]

[build]
mod = "cache"

[dependencies]
"github.com/acme/httpie" = "v1.4.2"
"local/helper" = { path = "../helper" }

[replace]
"github.com/acme/httpie" = { path = "../httpie-local" }

[retract]
"v1.4.1" = "broken header"
"##;
        let m = Manifest::parse(src).expect("manifest");
        assert_eq!(m.module, "github.com/example/notes_api");
        assert_eq!(m.name, "notes_api");
        assert_eq!(m.edition, "3.0.6");
        assert_eq!(m.kind, PackageKind::Bin);
        assert_eq!(m.role, ArchRole::App);
        assert_eq!(m.layers, vec!["sql", "net"]);
        assert_eq!(m.profile, QualityProfile::Strict);
        assert_eq!(m.capabilities.len(), 6);
        assert_eq!(m.dependencies.len(), 2);
        assert_eq!(m.replace.len(), 1);
        assert_eq!(m.retract.len(), 1);
        assert_eq!(m.requirements_fingerprint().hex.len(), 64);
        assert!(!m.canonical_hash().hex.is_empty());
    }

    #[test]
    fn replace_rejects_the_string_spelling() {
        let src = "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[replace]\n\"github.com/acme/httpie\" = \"./httpie\"\n";
        let err = Manifest::parse(src).unwrap_err();
        assert!(
            err.message.contains("expected an inline table"),
            "unexpected error: {err:?}"
        );
    }

    #[test]
    fn required_fields_and_closed_schema() {
        assert!(Manifest::parse("[package]\nname = \"d\"\n")
            .unwrap_err()
            .message
            .contains("edition"));
        assert!(Manifest::parse("[package]\nedition = \"3.0.6\"\n")
            .unwrap_err()
            .message
            .contains("name"));
        assert!(
            Manifest::parse("[package]\nname = \"d\"\nedition = \"3.0.9\"\n")
                .unwrap_err()
                .message
                .contains("unsupported edition")
        );
        assert!(Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[arch]\nrole = \"std\"\n"
        )
        .unwrap_err()
        .message
        .contains("reserved"));
        assert!(Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[quality]\nprofile = \"off\"\n"
        )
        .unwrap_err()
        .message
        .contains("off"));
        assert!(Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[mystery]\nx = 1\n"
        )
        .unwrap_err()
        .message
        .contains("UNKNOWN_FIELD"));
        assert!(Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\nedition = \"3.0.5\"\n"
        )
        .unwrap_err()
        .message
        .contains("duplicate"));
        assert_eq!(
            Manifest::parse("[package]\nname = \"d\"\nedition = \"3.0.6\"\n")
                .unwrap()
                .kind,
            PackageKind::Lib
        );
        assert_eq!(
            Manifest::parse(
                "[package]\nname = \"d\"\nedition = \"3.0.6\"\nentry = \"src/main.lat\"\n"
            )
            .unwrap()
            .kind,
            PackageKind::Bin
        );
        assert!(
            Manifest::parse("[package]\nname = \"d\"\nedition = \"3.0.6\"\n")
                .unwrap()
                .capabilities
                .is_empty()
        );
    }

    #[test]
    fn hash_changes_with_quality() {
        let a = Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[quality]\nprofile = \"strict\"\n",
        )
        .unwrap();
        let b = Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
        assert_ne!(a.canonical_hash(), b.canonical_hash());
    }

    /// D-84: the FP contract is a manifest field, and it is part of the hash a
    /// lock names — two packages that build different artifacts are two
    /// packages (§1.2).
    #[test]
    fn fp_contract_is_declared_in_the_manifest() {
        let base = "[package]\nname = \"d\"\nedition = \"3.0.6\"\n";
        let strict = Manifest::parse(base).unwrap();
        assert_eq!(strict.fp, FpContract::Strict);
        let fast = Manifest::parse(&format!("{base}[quality]\nfp = \"fast\"\n")).unwrap();
        assert_eq!(fast.fp, FpContract::Fast);
        assert_eq!(fast.fp.name(), "fast");
        assert_ne!(strict.canonical_hash(), fast.canonical_hash());
        let bad = Manifest::parse(&format!("{base}[quality]\nfp = \"loose\"\n"))
            .expect_err("an unknown fp contract is refused");
        assert!(
            bad.message.contains("fp must be strict|fast"),
            "{}",
            bad.message
        );
    }

    #[test]
    fn lock_round_trip_and_tree_hash() {
        let src = r##"format = 1

[toolchain]
edition = "3.0.6"
stdlib_tree = "#abc"

[requirements]
fingerprint = "#def"

[[modules]]
path = "github.com/acme/httpie"
version = "v1.4.2"
commit = "0123456789012345678901234567890123456789"
tree = "#123"
origin = "git"
indirect = false
graph_only = false
local_path = "local/httpie"

[[modules.requires]]
path = "github.com/acme/verifier/v2"
version = "v2.1.0"
"##;
        let l = Lock::parse(src).unwrap();
        assert_eq!(l.modules.len(), 1);
        assert_eq!(
            l.modules[0].requires,
            vec![("github.com/acme/verifier/v2".into(), "v2.1.0".into())]
        );
        assert_eq!(Lock::parse(&l.to_string()).unwrap(), l);
        let h = pkg_tree_hash(std::path::Path::new("../../stdlib")).unwrap();
        assert_eq!(h.hex.len(), 64);
    }

    #[test]
    fn comments_and_arrays() {
        let t = Toml::parse("a = [\"x\", \"y\"] # tail\n[b]\nc = true\n").unwrap();
        let a = t.root.get("a").expect("root array");
        assert_eq!(a.strings(), vec!["x", "y"]);
        assert_eq!(t.bool_val("b", "c"), Some(true));
    }

    #[test]
    fn providers_defaults_to_open_and_parses_strict() {
        let base = "[package]\nname = \"d\"\nedition = \"3.0.6\"\n";
        assert_eq!(
            Manifest::parse(base).unwrap().providers,
            ProvidersMode::Open
        );
        let strict =
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[quality]\nproviders = \"strict\"\n";
        assert_eq!(
            Manifest::parse(strict).unwrap().providers,
            ProvidersMode::Strict
        );
        let bad =
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[quality]\nproviders = \"loose\"\n";
        assert!(Manifest::parse(bad)
            .unwrap_err()
            .message
            .contains("providers must be open|strict"));
    }

    #[test]
    fn providers_mode_enters_both_hashes() {
        // Rule 4 (`docs/design/TESTABILITY.md` §2): the provider discipline is part of
        // the program's identity and of the lock's fingerprint — a lock cut
        // under `open` must not silently govern a `strict` package.
        let open = Manifest::parse("[package]\nname = \"d\"\nedition = \"3.0.6\"\n").unwrap();
        let strict = Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[quality]\nproviders = \"strict\"\n",
        )
        .unwrap();
        assert_ne!(open.canonical_hash(), strict.canonical_hash());
        assert_ne!(
            open.requirements_fingerprint(),
            strict.requirements_fingerprint()
        );
        // The whole `[quality]` tuple is in the fingerprint (SPEC §1.2):
        // changing the profile changes the lock, not only the program hash.
        let standard = Manifest::parse(
            "[package]\nname = \"d\"\nedition = \"3.0.6\"\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
        assert_ne!(
            open.requirements_fingerprint(),
            standard.requirements_fingerprint()
        );
    }
}
