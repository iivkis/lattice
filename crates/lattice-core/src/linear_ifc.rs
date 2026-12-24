//! Linearity/separation residuals (`E3xxx`), information-flow labels (`E3004`),
//! effect inclusion (`E3005`) and borrow regions (SPEC §4.2–§4.4, §6.1).
//!
//! This module is the TCB's model of the ownership judgement. It is deliberately
//! small and purely functional: the checker in `lattice-expand` computes
//! residuals, and every join is re-validated here.

use crate::cert_check::CertError;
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
    /// Parts of a still-live binding that have been moved out, by binding name.
    /// A binding absent from this map is either live and whole, or consumed.
    pub parts: BTreeMap<String, Vec<PlaceKey>>,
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

    /// Consume one *place* of a linear binding (§4.2–§4.3, D-33).
    ///
    /// The whole binding (`place` is `["h"]`) behaves exactly like [`Residual::consume`].
    /// A part (`["h", "buf"]`) is consumed on its own: the first move of a part
    /// leaves the rest of the binding live, a second move of the same part (or of
    /// a place inside it) is `E3001/DOUBLE_CONSUME`, and consuming the whole
    /// binding retires every part with it. Parts are kept sorted and without a
    /// covered entry, so two residuals reached by different paths can be compared.
    pub fn consume_place(&mut self, place: &PlaceKey) -> Result<(), LinearError> {
        let Some(name) = place.first() else {
            return Ok(());
        };
        if !self.bindings.contains_key(name) {
            return Ok(());
        }
        let state = self.parts.entry(name.clone()).or_default();
        match self.bindings.get(name) {
            Some(BindState::Consumed) => {
                return Err(LinearError::new(format!(
                    "own binding `{name}` is used after it was consumed"
                )));
            }
            _ => {}
        }
        if place.len() == 1 {
            self.bindings.insert(name.clone(), BindState::Consumed);
            self.parts.remove(name);
            return Ok(());
        }
        if state.iter().any(|p| key_covers(p, place)) {
            return Err(LinearError::new(format!(
                "`{}` is used after it was moved out of `{name}`",
                place[1..].join(".")
            )));
        }
        state.retain(|p| !key_covers(place, p));
        state.push(place.clone());
        state.sort();
        Ok(())
    }

    /// The place `name` currently stands in, as residual text: `{name=live}`
    /// while nothing left, `{h.parts=[buf], h=live}` once `h.buf` has.
    pub fn describe_binding(&self, name: &str) -> String {
        let state = match self.bindings.get(name) {
            Some(BindState::Live) => "live",
            Some(BindState::Consumed) => "consumed",
            None => return format!("{{{name} is not a binding}}"),
        };
        match self.parts.get(name) {
            Some(parts) if !parts.is_empty() => {
                let paths: Vec<String> = parts.iter().map(|p| p[1..].join(".")).collect();
                format!("{{{name}.parts=[{}], {name}={state}}}", paths.join(", "))
            }
            _ => format!("{{{name}={state}}}"),
        }
    }

    /// Whether the place has been moved out of its binding.
    pub fn place_consumed(&self, place: &PlaceKey) -> bool {
        let Some(name) = place.first() else {
            return false;
        };
        match self.bindings.get(name) {
            Some(BindState::Consumed) => true,
            Some(BindState::Live) => place.len() > 1
                && self
                    .parts
                    .get(name)
                    .map(|ps| ps.iter().any(|p| key_covers(p, place)))
                    .unwrap_or(false),
            None => false,
        }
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

/// A place: a binding name followed by its projection labels (`["h", "buf"]`).
pub type PlaceKey = Vec<String>;

/// Whether `prefix` names `place` or a place that contains it.
fn key_covers(prefix: &PlaceKey, place: &PlaceKey) -> bool {
    place.len() >= prefix.len() && place[..prefix.len()] == prefix[..]
}

/// One linear binding of a function, as discovered by the untrusted lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MoveEntry {
    pub name: String,
    /// Whether the binding's type is linear (`!Copy`, or `own`).
    pub linear: bool,
    /// Paths of moved-out parts (each path starts with the binding's name).
    pub partials: Vec<PlaceKey>,
    /// Whether the whole binding was consumed on some path.
    pub whole: bool,
    /// Whether the whole binding was consumed more than once.
    pub twice: bool,
}

/// The moves one function performs (§4.2–§4.3). The lowering builds this list;
/// [`check_move_cert`] decides whether it is consistent — discovery is untrusted
/// (§6.1), and this is the certificate the TCB re-checks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MoveCert {
    pub function: String,
    pub bindings: Vec<MoveEntry>,
}

/// Re-check a move certificate against the residual model.
///
/// A linear binding may be consumed once, whole, or part by part, never both
/// and never twice; a `Copy` binding is not linear at all, so any recorded move
/// of one is a broken certificate rather than a silent success.
pub fn check_move_cert(cert: &MoveCert) -> Result<Residual, CertError> {
    let mut residual = Residual::new();
    for b in &cert.bindings {
        if !b.linear {
            if b.whole || !b.partials.is_empty() {
                return Err(CertError::new(format!(
                    "move certificate records a move of `Copy` binding `{}` in `{}` (a Copy value is never consumed)",
                    b.name, cert.function
                )));
            }
            residual.declare_copy(b.name.clone());
            continue;
        }
        residual.declare(b.name.clone());
        let mut sorted = b.partials.clone();
        sorted.sort();
        // A part that is moved twice is not two moves but a use after the move
        // (§4.3): the certificate says so instead of listing the path twice.
        for pair in sorted.windows(2) {
            if pair[0] == pair[1] {
                return Err(CertError::new(format!(
                    "`{}` is used after it was moved out of `{}`",
                    pair[0][1..].join("."),
                    b.name
                )));
            }
        }
        for place in &sorted {
            if place.first().map(|s| s.as_str()) != Some(b.name.as_str()) || place.len() < 2 {
                return Err(CertError::new(format!(
                    "move certificate has a malformed part path {place:?} for `{}` in `{}`",
                    b.name, cert.function
                )));
            }
        }
        if b.twice {
            return Err(CertError::new(format!(
                "own binding `{}` is used after it was consumed",
                b.name
            )));
        }
        if b.whole && !b.partials.is_empty() {
            // Allowed only when the parts are retired by the whole move: a part
            // taken after the whole binding left is what this rejects.
            residual.consume(&b.name).map_err(|e| CertError::new(e.message))?;
            for place in &sorted {
                if residual.place_consumed(place) {
                    continue;
                }
                residual
                    .consume_place(place)
                    .map_err(|e| CertError::new(e.message))?;
            }
            continue;
        }
        if b.whole {
            residual.consume(&b.name).map_err(|e| CertError::new(e.message))?;
            if b.twice {
                return Err(CertError::new(format!(
                    "own binding `{}` is used after it was consumed",
                    b.name
                )));
            }
            continue;
        }
        for place in &sorted {
            residual
                .consume_place(place)
                .map_err(|e| CertError::new(e.message))?;
        }
    }
    Ok(residual)
}

/// One projection of a place, as the lowering resolved it (§4.3).
#[derive(Clone, Debug, PartialEq)]
pub enum Proj {
    /// A named field of a struct: `h.n`, `h.buf`.
    Field {
        /// Head of the type the field is read through (`Holder` for `own Holder`,
        /// `Holder` for `&Holder`).
        base: String,
        index: u32,
        name: String,
        ty: lattice_ast::surface::Type,
    },
    /// A tuple element: `t.1`.
    Tuple {
        base: String,
        index: u32,
        ty: lattice_ast::surface::Type,
    },
}

/// A *place*: what an expression like `h.buf` or `t.0` names — a binding plus
/// the projections applied to it. Ownership is decided per place (§4.2–§4.3).
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    pub root: String,
    pub steps: Vec<Proj>,
}

impl Place {
    pub fn whole() -> Place {
        Place {
            root: String::new(),
            steps: Vec::new(),
        }
    }

    pub fn whole_named(root: impl Into<String>) -> Place {
        Place {
            root: root.into(),
            steps: Vec::new(),
        }
    }

    pub fn is_whole(&self) -> bool {
        self.steps.is_empty()
    }

    pub fn describe(&self) -> String {
        let mut s = self.root.clone();
        for step in &self.steps {
            match step {
                Proj::Field { name, .. } => {
                    s.push('.');
                    s.push_str(name);
                }
                Proj::Tuple { index, .. } => {
                    s.push('.');
                    s.push_str(&index.to_string());
                }
            }
        }
        s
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
