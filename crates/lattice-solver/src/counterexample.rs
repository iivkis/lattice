//! Rejections and concrete counterexamples (CEGSS, SPEC §15).
//!
//! A solver never returns "unknown" as success: either a `ProofCert` or a
//! `Reject` carrying a concrete model (when one exists) or the residual goal.

use lattice_core::Goal;
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    pub assignments: BTreeMap<String, i128>,
    /// The part of the goal that fails under the assignment.
    pub violated: String,
}

impl Counterexample {
    pub fn new(assignments: BTreeMap<String, i128>, violated: impl Into<String>) -> Counterexample {
        Counterexample {
            assignments,
            violated: violated.into(),
        }
    }
    /// `CE` field of the CEGSS line (§15.2).
    pub fn ce_field(&self) -> String {
        if self.assignments.is_empty() {
            return "model found".into();
        }
        self.assignments
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

impl fmt::Display for Counterexample {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.ce_field())
    }
}

/// A solver rejection: always carries a code and either a CE or a residual goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reject {
    pub code: &'static str,
    pub sub: &'static str,
    pub message: String,
    pub residual: Option<String>,
    pub counterexample: Option<Counterexample>,
}

impl Reject {
    pub fn new(code: &'static str, sub: &'static str, message: impl Into<String>) -> Reject {
        Reject {
            code,
            sub,
            message: message.into(),
            residual: None,
            counterexample: None,
        }
    }
    pub fn with_residual(mut self, r: impl Into<String>) -> Reject {
        self.residual = Some(r.into());
        self
    }
    pub fn with_counterexample(mut self, ce: Counterexample) -> Reject {
        self.counterexample = Some(ce);
        self
    }
    /// `E2002/UNPROVABLE`-style label (§15.2 label format).
    pub fn label(&self) -> String {
        format!("{}/{}", self.code, self.sub)
    }
    pub fn goal_reject(goal: &Goal, message: impl Into<String>) -> Reject {
        Reject::new("E2002", "UNPROVABLE", message).with_residual(goal.statement.clone())
    }
    pub fn budget(goal: &Goal, used: u64) -> Reject {
        Reject::new(
            "E4002",
            "SOLVER_BUDGET",
            format!("solver budget exhausted after {used} steps"),
        )
        .with_residual(goal.statement.clone())
    }
    pub fn nonlinear(goal: &Goal) -> Reject {
        Reject::new(
            "E2002",
            "NONLINEAR",
            "nonlinear goal: products of variables are only dischargeable via `cong` lemmas",
        )
        .with_residual(goal.statement.clone())
    }
    pub fn format_cegss(&self, file: &str, line: u32, goal: &str) -> String {
        let ce = self
            .counterexample
            .as_ref()
            .map(|c| c.ce_field())
            .or_else(|| self.residual.clone())
            .unwrap_or_else(|| "no model".into());
        format!(
            "◄ ⚠ REJECT {file}:{line} [{}]: {goal} | CE: {ce}",
            self.label()
        )
    }
}

impl fmt::Display for Reject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.label(), self.message)?;
        if let Some(ce) = &self.counterexample {
            write!(f, " | CE: {ce}")?;
        } else if let Some(r) = &self.residual {
            write!(f, " | residual: {r}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cegss_line_format() {
        let mut m = BTreeMap::new();
        m.insert("i".to_string(), 7);
        let r = Reject::new("E2002", "UNPROVABLE", "index in bounds")
            .with_counterexample(Counterexample::new(m, "i < 8"));
        let line = r.format_cegss("src/main.lat", 12, "i < 8");
        assert!(line.starts_with("◄ ⚠ REJECT src/main.lat:12 [E2002/UNPROVABLE]"));
        assert!(line.contains("CE: i=7"));
    }
}
