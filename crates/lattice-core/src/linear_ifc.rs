//! Linearity/separation residuals (`E3xxx`), information-flow labels (`E3004`),
//! effect inclusion (`E3005`) and borrow regions (SPEC §4.2–§4.4, §6.1).
//!
//! This module is the TCB's model of the ownership judgement. It is deliberately
//! small and purely functional: the checker in `lattice-expand` computes
//! residuals, and every join is re-validated here.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// A flow label: `Public ⊑ Secret` (§4.4).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Label {
    Public,
    Secret,
}

impl Label {
    /// Least upper bound. Every operation's result label is the join of its
    /// operands' labels, which is what makes implicit flows impossible.
    pub fn join(self, other: Label) -> Label {
        if self == Label::Secret || other == Label::Secret {
            Label::Secret
        } else {
            Label::Public
        }
    }
    pub fn leq(self, other: Label) -> bool {
        self <= other
    }
    pub fn name(self) -> &'static str {
        match self {
            Label::Public => "Public",
            Label::Secret => "Secret",
        }
    }
}

/// A set of capability names (effects). Inclusion is upward-closed on the
/// declared side: `used ⊆ declared` (§4.4).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct EffectSet {
    pub caps: BTreeSet<String>,
}

impl EffectSet {
    pub fn empty() -> EffectSet {
        EffectSet::default()
    }
    pub fn of<I: IntoIterator<Item = S>, S: Into<String>>(caps: I) -> EffectSet {
        EffectSet {
            caps: caps.into_iter().map(Into::into).collect(),
        }
    }
    pub fn insert(&mut self, cap: impl Into<String>) {
        self.caps.insert(cap.into());
    }
    pub fn union(&self, other: &EffectSet) -> EffectSet {
        EffectSet {
            caps: self.caps.union(&other.caps).cloned().collect(),
        }
    }
    pub fn subset(&self, other: &EffectSet) -> bool {
        self.caps.is_subset(&other.caps)
    }
    pub fn difference(&self, other: &EffectSet) -> Vec<String> {
        self.caps.difference(&other.caps).cloned().collect()
    }
    pub fn is_empty(&self) -> bool {
        self.caps.is_empty()
    }
    pub fn names(&self) -> Vec<String> {
        self.caps.iter().cloned().collect()
    }
}

impl fmt::Display for EffectSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "({})",
            self.caps.iter().cloned().collect::<Vec<_>>().join(", ")
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BindState {
    /// An `own` binding that is still live and must be consumed on every path.
    Live,
    /// Already moved/freed; any further use is `E3001/DOUBLE_CONSUME`.
    Consumed,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Residual {
    pub bindings: BTreeMap<String, BindState>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearError {
    pub message: String,
    pub residual: Option<String>,
}

impl LinearError {
    fn new(message: impl Into<String>) -> LinearError {
        LinearError {
            message: message.into(),
            residual: None,
        }
    }
    fn with_residual(mut self, r: impl Into<String>) -> LinearError {
        self.residual = Some(r.into());
        self
    }
}

impl fmt::Display for LinearError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl Residual {
    pub fn new() -> Residual {
        Residual::default()
    }

    pub fn live(&self, name: &str) -> bool {
        matches!(self.bindings.get(name), Some(BindState::Live))
    }

    pub fn declare(&mut self, name: impl Into<String>) {
        self.bindings.insert(name.into(), BindState::Live);
    }

    pub fn declare_copy(&mut self, name: impl Into<String>) {
        // `Copy` bindings do not participate in the linear residual; tracking
        // them would report spurious leaks.
        let _ = name;
    }

    /// Consume an `own` binding. Using a consumed binding twice is
    /// `E3001/DOUBLE_CONSUME`.
    pub fn consume(&mut self, name: &str) -> Result<(), LinearError> {
        match self.bindings.get(name) {
            Some(BindState::Live) => {
                self.bindings.insert(name.to_string(), BindState::Consumed);
                Ok(())
            }
            Some(BindState::Consumed) => Err(LinearError::new(format!(
                "own binding `{name}` is used after it was consumed"
            ))),
            None => Ok(()),
        }
    }

    /// Read a binding for a borrow: legal while live, illegal after a move.
    pub fn borrow(&self, name: &str) -> Result<(), LinearError> {
        match self.bindings.get(name) {
            Some(BindState::Consumed) => Err(LinearError::new(format!(
                "borrow of `{name}` after it was consumed (owner not live)"
            ))),
            _ => Ok(()),
        }
    }

    /// Join two branch residuals. Branch-local bindings may differ, so both
    /// sides are compared only on the bindings that existed before the join
    /// (`live_in`). Any mismatch is `E3003/LEAK`.
    pub fn join(&self, other: &Residual, live_in: &[String]) -> Result<Residual, LinearError> {
        let mut out = Residual::new();
        for name in live_in {
            let a = self
                .bindings
                .get(name)
                .copied()
                .unwrap_or(BindState::Consumed);
            let b = other
                .bindings
                .get(name)
                .copied()
                .unwrap_or(BindState::Consumed);
            if a != b {
                let (leak_side, state) = if a == BindState::Live {
                    ("then-branch", "live")
                } else {
                    ("else-branch", "live")
                };
                return Err(LinearError::new(format!(
                    "residual mismatch at join for `{name}`: {} keeps it {state}, the other branch consumes it",
                    if leak_side == "then-branch" { "then-branch" } else { "else-branch" }
                ))
                .with_residual(self.describe()));
            }
            out.bindings.insert(name.clone(), a);
        }
        // bindings introduced after the join point are not part of the residual
        Ok(out)
    }

    /// At function exit every `own` binding must have been consumed (§4.2).
    pub fn finish(&self) -> Result<(), LinearError> {
        let leaks: Vec<&String> = self
            .bindings
            .iter()
            .filter(|(_, s)| **s == BindState::Live)
            .map(|(k, _)| k)
            .collect();
        if leaks.is_empty() {
            Ok(())
        } else {
            Err(LinearError::new(format!(
                "own binding(s) not consumed on this path: {}",
                leaks
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ))
            .with_residual(self.describe()))
        }
    }

    pub fn describe(&self) -> String {
        let mut parts = Vec::new();
        for (k, v) in &self.bindings {
            parts.push(format!(
                "{}={}",
                k,
                match v {
                    BindState::Live => "live",
                    BindState::Consumed => "consumed",
                }
            ));
        }
        format!("{{{}}}", parts.join(", "))
    }

    /// `par` lanes must have disjoint footprints (§4.6.5, `E3003/PAR_ALIAS`).
    pub fn disjoint_with(&self, other: &Residual) -> Result<(), LinearError> {
        for (name, state) in &self.bindings {
            if *state == BindState::Live && other.live(name) {
                return Err(LinearError::new(format!(
                    "par lane footprints overlap on `{name}` (E3003/PAR_ALIAS)"
                )));
            }
        }
        Ok(())
    }
}

/// Owner → view dependency edges for paired borrow returns (§4.3).
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct BorrowGraph {
    pub edges: Vec<(String, String)>,
}

impl BorrowGraph {
    pub fn add_edge(&mut self, owner: impl Into<String>, view: impl Into<String>) {
        self.edges.push((owner.into(), view.into()));
    }
    pub fn views_of(&self, owner: &str) -> Vec<&String> {
        self.edges
            .iter()
            .filter(|(o, _)| o == owner)
            .map(|(_, v)| v)
            .collect()
    }
    /// Consuming an owner while a view is live is `E3001`.
    pub fn check_owner_consumed(&self, owner: &str, live: &[String]) -> Result<(), LinearError> {
        for view in self.views_of(owner) {
            if live.iter().any(|l| l == view) {
                return Err(LinearError::new(format!(
                    "owner `{owner}` consumed while view `{view}` is live"
                )));
            }
        }
        Ok(())
    }
}

/// Check an information-flow edge: a `Secret` value may not reach a `Public`
/// sink without `declassify` (§4.4, `E3004`).
pub fn check_flow(src: Label, dst: Label, site: &str, declassified: bool) -> Result<(), String> {
    if src == Label::Secret && dst == Label::Public && !declassified {
        Err(format!(
            "Secret value flows to a Public position at {site} without `declassify`"
        ))
    } else {
        Ok(())
    }
}

/// Control dependence on secret data is rejected outright (`E3004`).
pub fn check_control_label(cond: Label, site: &str) -> Result<(), String> {
    if cond == Label::Secret {
        Err(format!(
            "control flow depends on a Secret value at {site} (branch/loop/index/shift)"
        ))
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn residual_joins_and_leaks() {
        let mut a = Residual::new();
        a.declare("db");
        let mut b = Residual::new();
        b.declare("db");
        b.consume("db").unwrap();
        let live_in = vec!["db".to_string()];
        assert!(a.join(&b, &live_in).is_err());

        let mut c = Residual::new();
        c.declare("db");
        c.consume("db").unwrap();
        let mut d = Residual::new();
        d.declare("db");
        d.consume("db").unwrap();
        let j = c.join(&d, &live_in).unwrap();
        assert!(!j.live("db"));
        assert!(j.finish().is_ok());
    }

    #[test]
    fn double_consume_detected() {
        let mut r = Residual::new();
        r.declare("x");
        r.consume("x").unwrap();
        assert!(r.consume("x").is_err());
        assert!(r.borrow("x").is_err());
    }

    #[test]
    fn labels_join() {
        assert_eq!(Label::Public.join(Label::Secret), Label::Secret);
        assert!(check_flow(Label::Secret, Label::Public, "log", false).is_err());
        assert!(check_flow(Label::Secret, Label::Public, "log", true).is_ok());
        assert!(check_control_label(Label::Secret, "if").is_err());
    }

    #[test]
    fn effects_inclusion() {
        let used = EffectSet::of(["sql", "net"]);
        let declared = EffectSet::of(["sql", "net", "clock"]);
        assert!(used.subset(&declared));
        assert_eq!(declared.difference(&used), vec!["clock".to_string()]);
        assert!(!declared.subset(&used));
    }

    #[test]
    fn par_alias() {
        let mut a = Residual::new();
        a.declare("buf");
        let mut b = Residual::new();
        b.declare("buf");
        assert!(a.disjoint_with(&b).is_err());
    }
}
