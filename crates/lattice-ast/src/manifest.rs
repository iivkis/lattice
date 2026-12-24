//! `lat.toml` / `lat.lock` (SPEC §1.2). A self-contained parser for the TOML
//! subset the manifest needs; no external crates.

use crate::core::DOMAIN_CANON;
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
                for seg in &current {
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
            let key = line[..eq].trim().to_string();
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
    pub fn policy_enabled(self, code: crate::diag::ErrorCode) -> bool {
        match self {
            QualityProfile::Strict => code.is_policy(),
            QualityProfile::Standard => matches!(
                code,
                crate::diag::ErrorCode::DeadDecl
                    | crate::diag::ErrorCode::UselessValue
                    | crate::diag::ErrorCode::Hollow
                    | crate::diag::ErrorCode::ExternInApp
            ),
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

#[derive(Clone, Debug, Default)]
pub struct Manifest {
    pub name: String,
    pub version: String,
    pub edition: String,
    pub kind: PackageKind,
    pub entry: String,
    pub role: ArchRole,
    pub layers: Vec<String>,
    pub profile: QualityProfile,
    pub executor: Executor,
    pub deterministic: bool,
    pub capabilities: Vec<String>,
    /// `[solver] budget_steps` (§6.3): solver iterations per obligation. A
    /// deterministic step count, never wall-clock — an exhausted budget is
    /// `E4002/SOLVER_BUDGET` with the residual goal.
    pub budget_steps: u64,
    /// `[dependencies]` entries: (name, path, hash)
    pub dependencies: Vec<(String, String, Option<String>)>,
    pub raw: Toml,
}

impl Manifest {
    pub fn default_for(name: &str) -> Manifest {
        Manifest {
            name: name.to_string(),
            version: "0.1.0".to_string(),
            edition: "3.0.1".to_string(),
            kind: PackageKind::Bin,
            entry: "src/main.lat".to_string(),
            role: ArchRole::App,
            layers: vec![],
            profile: QualityProfile::Strict,
            executor: Executor::Multi,
            deterministic: false,
            capabilities: vec!["stdio".to_string(), "env".to_string(), "clock".to_string()],
            budget_steps: 20_000,
            dependencies: vec![],
            raw: Toml::default(),
        }
    }

    pub fn parse(text: &str) -> Result<Manifest, TomlError> {
        let toml = Toml::parse(text)?;
        let mut m = Manifest::default_for(
            &toml
                .str("package", "name")
                .unwrap_or_else(|| "package".to_string()),
        );
        if let Some(v) = toml.str("package", "version") {
            m.version = v;
        }
        if let Some(v) = toml.str("package", "edition") {
            if v != "3.0.1" {
                return Err(TomlError {
                    line: 0,
                    message: format!("edition must be \"3.0.1\", found \"{v}\""),
                });
            }
            m.edition = v;
        }
        if let Some(v) = toml.str("package", "kind") {
            m.kind = match v.as_str() {
                "bin" => PackageKind::Bin,
                "lib" => PackageKind::Lib,
                other => {
                    return Err(TomlError {
                        line: 0,
                        message: format!("kind must be \"bin\" or \"lib\", found \"{other}\""),
                    })
                }
            };
        }
        if let Some(v) = toml.str("package", "entry") {
            m.entry = v;
        }
        if let Some(v) = toml.str("arch", "role") {
            m.role = match v.as_str() {
                "app" => ArchRole::App,
                "driver" => ArchRole::Driver,
                "std" => ArchRole::Std,
                other => {
                    return Err(TomlError {
                        line: 0,
                        message: format!("role must be app|driver|std, found \"{other}\""),
                    })
                }
            };
        }
        m.layers = toml.array("arch", "layers");
        if let Some(v) = toml.str("quality", "profile") {
            m.profile = match v.as_str() {
                "strict" => QualityProfile::Strict,
                "standard" => QualityProfile::Standard,
                "off" => {
                    return Err(TomlError {
                        line: 0,
                        message: "profile \"off\" is not a valid quality profile (SPEC §8, R-11); \
                                  use \"strict\" or \"standard\""
                            .into(),
                    })
                }
                other => {
                    return Err(TomlError {
                        line: 0,
                        message: format!("unknown profile \"{other}\""),
                    })
                }
            };
        }
        if let Some(v) = toml.str("runtime", "executor") {
            m.executor = match v.as_str() {
                "multi" => Executor::Multi,
                "single" => Executor::Single,
                other => {
                    return Err(TomlError {
                        line: 0,
                        message: format!("executor must be multi|single, found \"{other}\""),
                    })
                }
            };
        }
        if let Some(v) = toml.bool_val("runtime", "deterministic") {
            m.deterministic = v;
        }
        if let Some(v) = toml.int("solver", "budget_steps") {
            if v <= 0 {
                return Err(TomlError {
                    line: 0,
                    message: format!("budget_steps must be positive, found {v}"),
                });
            }
            m.budget_steps = v as u64;
        }
        if toml.get("capabilities", "allowed").is_some() {
            m.capabilities = toml.array("capabilities", "allowed");
        }
        if let Some(deps) = toml.section("dependencies") {
            for (k, v) in deps {
                match v {
                    TomlValue::Table(t) => {
                        let path = t
                            .get("path")
                            .and_then(|x| x.as_str())
                            .unwrap_or_default()
                            .to_string();
                        let hash = t
                            .get("hash")
                            .and_then(|x| x.as_str())
                            .map(|s| s.trim_start_matches('#').to_string());
                        m.dependencies.push((k.clone(), path, hash));
                    }
                    TomlValue::Str(s) => m.dependencies.push((k.clone(), s.clone(), None)),
                    _ => {}
                }
            }
        }
        m.raw = toml;
        Ok(m)
    }

    /// `[arch]`, `[quality]` and `[runtime]` participate in `canonical_hash`
    /// (§1.2), together with the package identity.
    pub fn canonical_hash(&self) -> Hash {
        let mut e = Encoder::new();
        e.tag(0x50);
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
        e.u8(match self.executor {
            Executor::Multi => 0,
            Executor::Single => 1,
        });
        e.bool(self.deterministic);
        e.u32(self.capabilities.len() as u32);
        for c in &self.capabilities {
            e.str(c);
        }
        for (n, p, h) in &self.dependencies {
            e.str(n);
            e.str(p);
            e.str(h.as_deref().unwrap_or(""));
        }
        domain_hash(DOMAIN_CANON, &e.finish())
    }

    pub fn lockfile(&self) -> String {
        let mut out = String::new();
        out.push_str("# generated by lat; do not edit\n");
        out.push_str("version = 3\n\n");
        out.push_str("[package]\n");
        out.push_str(&format!("name = \"{}\"\n", self.name));
        out.push_str(&format!(
            "canonical = \"{}\"\n\n",
            self.canonical_hash().hex
        ));
        out.push_str("[dependencies]\n");
        for (n, p, h) in &self.dependencies {
            out.push_str(&format!(
                "{} = {{ path = \"{}\", hash = \"#{}\" }}\n",
                n,
                p,
                h.as_deref().unwrap_or("")
            ));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_reference_manifest() {
        let src = r##"
[package]
name    = "notes_api"
version = "0.1.0"
edition = "3.0.1"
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

[capabilities]
allowed = ["sql", "net", "crypto", "env", "clock", "stdio"]

[dependencies]
stdlib = { path = "stdlib", hash = "#abc" }
"##;
        let m = Manifest::parse(src).expect("manifest");
        assert_eq!(m.name, "notes_api");
        assert_eq!(m.kind, PackageKind::Bin);
        assert_eq!(m.role, ArchRole::App);
        assert_eq!(m.layers, vec!["sql", "net"]);
        assert_eq!(m.profile, QualityProfile::Strict);
        assert_eq!(m.capabilities.len(), 6);
        assert_eq!(m.dependencies.len(), 1);
        assert!(!m.canonical_hash().hex.is_empty());
    }

    #[test]
    fn profile_off_is_rejected() {
        let e = Manifest::parse("[quality]\nprofile = \"off\"\n").unwrap_err();
        assert!(e.message.contains("off"));
    }

    #[test]
    fn hash_changes_with_quality() {
        let a = Manifest::parse("[quality]\nprofile = \"strict\"\n").unwrap();
        let b = Manifest::parse("[quality]\nprofile = \"standard\"\n").unwrap();
        assert_ne!(a.canonical_hash(), b.canonical_hash());
    }

    #[test]
    fn comments_and_arrays() {
        let t = Toml::parse("a = [\"x\", \"y\"] # tail\n[b]\nc = true\n").unwrap();
        let a = t.root.get("a").expect("root array");
        assert_eq!(a.strings(), vec!["x", "y"]);
        assert_eq!(t.bool_val("b", "c"), Some(true));
    }
}
