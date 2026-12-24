//! Law 3: global linearity of `Escrow[T]`, `E6003` (§9).
//!
//! An escrow is a value held on one node's behalf by another; across the whole
//! choreography it must be sent at most once and refunded or committed exactly
//! once. Conservation is a global count, which is why it cannot be checked on a
//! single projection.

use crate::ast::{ChorExpr, ChorFn, ChorStmt};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use std::collections::BTreeMap;

fn escrow_error(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::ChorShape, Span::dummy(), msg).with_subcode("ESCROW")
}

/// How many times each escrow crossed.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Movement {
    pub sends: usize,
    pub commits: usize,
}

pub fn check(f: &ChorFn) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    let mut moves: BTreeMap<String, Movement> = BTreeMap::new();
    // Every escrow parameter starts life owned once.
    for (name, loc) in &f.params {
        if loc.linear {
            moves.entry(name.clone()).or_default();
        }
    }
    walk(&f.body, &mut moves, &mut errors);
    for (name, m) in moves {
        if m.sends > 1 {
            errors.push(escrow_error(format!(
                "escrow `{name}` crossed {} times: global linearity allows one",
                m.sends
            )));
        }
    }
    errors
}

fn walk(body: &[ChorStmt], moves: &mut BTreeMap<String, Movement>, errors: &mut Vec<Diagnostic>) {
    for s in body {
        match s {
            ChorStmt::Send {
                value: ChorExpr::Var(v),
                linear,
                ..
            } => {
                let entry = moves.entry(v.clone()).or_default();
                if *linear {
                    entry.sends += 1;
                }
            }
            ChorStmt::Call {
                target,
                args,
                linear,
                ..
            } => {
                // A committing call consumes the escrow exactly once.
                if *linear && target.starts_with("commit") {
                    for a in args {
                        if let ChorExpr::Var(v) = a {
                            moves.entry(v.clone()).or_default().commits += 1;
                        }
                    }
                }
            }
            ChorStmt::Match { arms, .. } => {
                for a in arms {
                    let mut branch = moves.clone();
                    let mut branch_errors = Vec::new();
                    walk(&a.body, &mut branch, &mut branch_errors);
                    errors.extend(branch_errors);
                    // A branch may commit or send; the count that matters is the
                    // maximum over branches, because only one branch runs.
                    for (name, m) in branch {
                        let e = moves.entry(name).or_default();
                        e.sends = e.sends.max(m.sends);
                        e.commits = e.commits.max(m.commits);
                    }
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Arm, Located};

    fn base() -> ChorFn {
        ChorFn {
            name: "saga".into(),
            nodes: vec!["a".into(), "b".into()],
            params: vec![
                ("hold".into(), Located::new("a", true)),
                ("other".into(), Located::new("a", false)),
            ],
            rets: vec![("a".into(), true), ("b".into(), true)],
            body: Vec::new(),
        }
    }

    fn send(v: &str, src: &str, dst: &str) -> ChorStmt {
        ChorStmt::Send {
            value: ChorExpr::Var(v.into()),
            src: src.into(),
            dst: dst.into(),
            linear: true,
        }
    }

    #[test]
    fn one_crossing_is_fine() {
        let mut f = base();
        f.body = vec![send("hold", "a", "b")];
        assert!(check(&f).is_empty());
    }

    #[test]
    fn two_crossings_break_global_linearity_with_e6003() {
        let mut f = base();
        f.body = vec![send("hold", "a", "b"), send("hold", "b", "a")];
        let diags = check(&f);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, ErrorCode::ChorShape);
        assert_eq!(diags[0].code.code(), "E6003");
        assert_eq!(diags[0].subcode, Some("ESCROW"));
    }

    #[test]
    fn a_copy_value_can_cross_many_times() {
        let mut f = base();
        f.body = vec![
            ChorStmt::Send {
                value: ChorExpr::Var("other".into()),
                src: "a".into(),
                dst: "b".into(),
                linear: false,
            },
            ChorStmt::Send {
                value: ChorExpr::Var("other".into()),
                src: "a".into(),
                dst: "b".into(),
                linear: false,
            },
        ];
        assert!(check(&f).is_empty());
    }

    #[test]
    fn a_branch_commit_does_not_double_count() {
        let mut f = base();
        f.body = vec![ChorStmt::Match {
            scrutinee: ChorExpr::Var("other".into()),
            arms: vec![
                Arm {
                    tag: "Ok".into(),
                    body: vec![ChorStmt::Call {
                        node: "b".into(),
                        target: "commit_debit".into(),
                        args: vec![ChorExpr::Var("hold".into())],
                        result: None,
                        linear: true,
                    }],
                },
                Arm {
                    tag: "Err".into(),
                    body: vec![send("hold", "b", "a")],
                },
            ],
        }];
        assert!(check(&f).is_empty(), "only one arm runs");
    }

    #[test]
    fn movement_counts_are_reported() {
        let mut f = base();
        f.body = vec![send("hold", "a", "b"), send("hold", "b", "a")];
        let diags = check(&f);
        assert!(diags[0].message.contains("crossed 2 times"));
    }
}
