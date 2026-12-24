//! `#[cfg(expr)]` evaluation (SPEC §3.2).
//!
//! Deterministic over target facts with precedence `!` > `&&` > `||`,
//! left-associative and short-circuiting. An unknown fact is
//! `E1005/CFG_UNKNOWN_FACT` — never silently false.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::CfgExpr;
use lattice_ast::Span;
use std::collections::BTreeMap;

/// The target facts visible to `#[cfg]`. Only the four normative facts plus
/// declared features exist; anything else is unknown (`E1005`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TargetFacts {
    pub os: String,
    pub arch: String,
    pub freestanding: bool,
    pub test: bool,
    pub features: BTreeMap<String, bool>,
}

impl TargetFacts {
    pub fn linux_x86_64() -> TargetFacts {
        TargetFacts {
            os: "linux".into(),
            arch: "x86_64".into(),
            freestanding: false,
            test: false,
            features: BTreeMap::new(),
        }
    }
    pub fn with_features(mut self, feats: &[&str]) -> TargetFacts {
        for f in feats {
            self.features.insert((*f).to_string(), true);
        }
        self
    }
    pub fn set_feature(&mut self, f: &str, on: bool) {
        self.features.insert(f.to_string(), on);
    }

    /// The facts a `--triple` denotes (§15.2: `check --triple`, `build --triple`).
    ///
    /// Only the four normative facts exist, so a triple is accepted when its
    /// architecture is the first component and its OS is one of the spellings
    /// §3.2 evaluates. `none` as the vendor/OS component means freestanding.
    pub fn from_triple(triple: &str) -> Result<TargetFacts, String> {
        let parts: Vec<&str> = triple.split('-').collect();
        if parts.len() < 3 {
            return Err(format!(
                "`{triple}` is not a target triple (`<arch>-<vendor>-<os>[-env]`)"
            ));
        }
        let arch = parts[0];
        if !matches!(arch, "x86_64" | "aarch64" | "i686" | "riscv64") {
            return Err(format!(
                "unsupported architecture `{arch}` in `{triple}` (x86_64, aarch64, i686, riscv64)"
            ));
        }
        let os = parts
            .iter()
            .find_map(|p| match *p {
                "linux" => Some("linux"),
                "windows" => Some("windows"),
                "darwin" | "macos" | "apple" => Some("macos"),
                _ => None,
            })
            .ok_or_else(|| format!("no known OS in `{triple}` (linux, windows, macos)"))?;
        Ok(TargetFacts {
            os: os.to_string(),
            arch: arch.to_string(),
            freestanding: parts.contains(&"none"),
            test: false,
            features: BTreeMap::new(),
        })
    }

    /// `Some(bool)` when the fact is known, `None` when it is not.
    pub fn lookup(&self, fact: &str, value: Option<&str>) -> Option<bool> {
        match fact {
            "os" => Some(match value {
                Some(v) => self.os == v,
                None => true,
            }),
            "arch" => Some(match value {
                Some(v) => self.arch == v,
                None => true,
            }),
            "freestanding" => Some(self.freestanding),
            "test" => Some(self.test),
            other => self.features.get(other).copied(),
        }
    }
}

/// Evaluate a cfg expression. `Err` carries `E1005` with the unknown fact name.
pub fn eval(expr: &CfgExpr, facts: &TargetFacts) -> Result<bool, Diagnostic> {
    eval_at(expr, facts, Span::dummy())
}

pub fn eval_at(expr: &CfgExpr, facts: &TargetFacts, span: Span) -> Result<bool, Diagnostic> {
    match expr {
        CfgExpr::Atom { fact, value } => {
            facts.lookup(&fact.name, value.as_deref()).ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Cfg,
                    fact.span,
                    format!(
                        "unknown cfg fact `{}`{}",
                        fact.name,
                        value
                            .as_ref()
                            .map(|v| format!(" (= \"{v}\")"))
                            .unwrap_or_default()
                    ),
                )
                .with_subcode("CFG_UNKNOWN_FACT")
            })
        }
        CfgExpr::Not(inner) => Ok(!eval_at(inner, facts, span)?),
        CfgExpr::And(a, b) => {
            if !eval_at(a, facts, span)? {
                return Ok(false);
            }
            eval_at(b, facts, span)
        }
        CfgExpr::Or(a, b) => {
            if eval_at(a, facts, span)? {
                return Ok(true);
            }
            eval_at(b, facts, span)
        }
    }
}

/// Convert an `#[cfg(...)]` attribute into a `CfgExpr`.
///
/// The parser keeps attributes in their general `#[name(args)]` form, so
/// `cfg` is recognised here and its argument list is interpreted as the
/// `&&`-separated conjunction that the grammar's `#[cfg(a, b)]` sugar denotes.
pub fn attr_cfg(attr: &lattice_ast::surface::Attr) -> Option<Result<CfgExpr, Diagnostic>> {
    use lattice_ast::surface::{Attr, AttrArg, AttrValue};
    match attr {
        Attr::Cfg(e) => Some(Ok(e.clone())),
        Attr::Plain { name, args, span } if name.name == "cfg" => {
            if args.is_empty() {
                return Some(Err(cfg_error(
                    *span,
                    "`#[cfg(...)]` needs at least one fact",
                )));
            }
            let mut parts: Vec<CfgExpr> = Vec::new();
            for arg in args {
                match arg {
                    AttrArg::NameValue(id, AttrValue::Str(v)) => parts.push(CfgExpr::Atom {
                        fact: id.clone(),
                        value: Some(v.clone()),
                    }),
                    AttrArg::NameValue(id, _) => parts.push(CfgExpr::Atom {
                        fact: id.clone(),
                        value: None,
                    }),
                    AttrArg::Flag(id) => parts.push(CfgExpr::Atom {
                        fact: id.clone(),
                        value: None,
                    }),
                    _ => {
                        return Some(Err(cfg_error(
                            *span,
                            "unsupported `#[cfg]` argument; use `fact`, `fact = \"value\"`",
                        )))
                    }
                }
            }
            let mut it = parts.into_iter();
            let first = it.next().expect("checked non-empty");
            Some(Ok(it.fold(first, |acc, next| {
                CfgExpr::And(Box::new(acc), Box::new(next))
            })))
        }
        _ => None,
    }
}

fn cfg_error(span: Span, msg: &str) -> Diagnostic {
    Diagnostic::new(ErrorCode::Cfg, span, msg.to_string()).with_subcode("CFG_SYNTAX")
}

/// Whether an attribute list contains `#[cfg(...)]` that evaluates to false.
/// Returns `Ok(None)` when there is no cfg attribute at all.
pub fn item_enabled(
    attrs: &[lattice_ast::surface::Attr],
    facts: &TargetFacts,
) -> Result<Option<bool>, Diagnostic> {
    let mut enabled = None;
    for a in attrs {
        if let Some(expr) = attr_cfg(a) {
            let v = eval(&expr?, facts)?;
            enabled = Some(enabled.unwrap_or(true) && v);
        }
    }
    Ok(enabled)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::surface::Ident;

    fn atom(name: &str, value: Option<&str>) -> CfgExpr {
        CfgExpr::Atom {
            fact: Ident::new(name, Span::dummy()),
            value: value.map(|s| s.to_string()),
        }
    }

    #[test]
    fn precedence_and_short_circuit() {
        let facts = TargetFacts::linux_x86_64();
        // !test && (os = "linux" || arch = "wasm")
        let e = CfgExpr::And(
            Box::new(CfgExpr::Not(Box::new(atom("test", None)))),
            Box::new(CfgExpr::Or(
                Box::new(atom("os", Some("linux"))),
                Box::new(atom("arch", Some("wasm"))),
            )),
        );
        assert_eq!(eval(&e, &facts).unwrap(), true);
        let m = eval(
            &CfgExpr::Or(
                Box::new(atom("os", Some("linux"))),
                Box::new(atom("nope", None)),
            ),
            &facts,
        );
        assert_eq!(m.unwrap(), true, "short-circuit must not query `nope`");
    }

    #[test]
    fn unknown_fact_is_e1005() {
        let facts = TargetFacts::linux_x86_64();
        let err = eval(&atom("mystery", None), &facts).unwrap_err();
        assert_eq!(err.code.code(), "E1005");
        assert_eq!(err.subcode, Some("CFG_UNKNOWN_FACT"));
    }

    #[test]
    fn features_and_freestanding() {
        let facts = TargetFacts::linux_x86_64().with_features(&["fast_path"]);
        assert_eq!(eval(&atom("fast_path", None), &facts).unwrap(), true);
        assert_eq!(eval(&atom("freestanding", None), &facts).unwrap(), false);
        let mut f2 = facts.clone();
        f2.set_feature("fast_path", false);
        assert_eq!(eval(&atom("fast_path", None), &f2).unwrap(), false);
    }

    #[test]
    fn disabled_items_vanish() {
        use lattice_ast::surface::Attr;
        let facts = TargetFacts::linux_x86_64();
        let attrs = vec![Attr::Cfg(atom("test", None))];
        assert_eq!(item_enabled(&attrs, &facts).unwrap(), Some(false));
        assert_eq!(item_enabled(&[], &facts).unwrap(), None);
    }
}
