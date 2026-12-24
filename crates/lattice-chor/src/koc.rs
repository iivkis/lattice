//! Law 2: knowledge of choice, `E6002` (§9).
//!
//! A `match` whose outcome other nodes can observe must be preceded by a
//! `send_tag`. The check uses the typed locations from [`crate::locality`]: the
//! choice is made at the scrutinee's node, and every other node the arms touch
//! must have been told. It is conservative and deterministic — a `send_tag` on the
//! way in counts, one on the way out does not.

use crate::ast::{ChorExpr, ChorFn, ChorStmt, Node};
use crate::locality::Env;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use std::collections::BTreeSet;

fn koc_error(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::ChorKoc, Span::dummy(), msg).with_subcode("CHOR_KOC")
}

/// The nodes a statement list touches.
pub fn touched_nodes(body: &[ChorStmt]) -> BTreeSet<Node> {
    let mut out = BTreeSet::new();
    fn walk(body: &[ChorStmt], out: &mut BTreeSet<Node>) {
        for s in body {
            match s {
                ChorStmt::Let { .. } => {}
                ChorStmt::Send { src, dst, .. } | ChorStmt::SendTag { src, dst, .. } => {
                    out.insert(src.clone());
                    out.insert(dst.clone());
                }
                ChorStmt::Match { arms, .. } => {
                    for a in arms {
                        walk(&a.body, out);
                    }
                }
                ChorStmt::Call { node, .. } => {
                    out.insert(node.clone());
                }
            }
        }
    }
    walk(body, &mut out);
    out
}

/// The tags announced so far, as `(src, dst, tag)`.
#[derive(Default, Clone, Debug)]
pub struct Tags(pub Vec<(Node, Node, String)>);

impl Tags {
    pub fn announced(&self, src: &Node, dst: &Node) -> bool {
        self.0.iter().any(|(s, d, _)| s == src && d == dst)
    }
}

/// Where a scrutinee is evaluated.
pub fn scrutinee_node(e: &ChorExpr, env: &Env) -> Option<Node> {
    match e {
        ChorExpr::Call { node, .. } => Some(node.clone()),
        ChorExpr::Var(v) => env.get(v).map(|l| l.node.clone()),
        // A literal can be materialised at any node, so it constrains nothing.
        ChorExpr::Lit(_) => None,
    }
}

pub fn check(f: &ChorFn) -> Vec<Diagnostic> {
    let mut env = Env {
        nodes: f.nodes.clone(),
        ..Env::default()
    };
    for (name, loc) in &f.params {
        env.vars.insert(name.clone(), loc.clone());
    }
    let mut errors = Vec::new();
    check_body(&f.body, &env, &mut Tags::default(), &mut errors);
    errors
}

/// Walk a body, tracking the tags announced on the way and the location of every
/// value the arms could branch on.
pub fn check_body(body: &[ChorStmt], env: &Env, tags: &mut Tags, errors: &mut Vec<Diagnostic>) {
    let mut env = env.clone();
    for s in body {
        match s {
            ChorStmt::SendTag { tag, src, dst } => {
                tags.0.push((src.clone(), dst.clone(), tag.clone()));
            }
            ChorStmt::Let { name, expr, linear } => {
                if let Some(node) = scrutinee_node(expr, &env) {
                    env.vars
                        .insert(name.clone(), crate::ast::Located::new(node, *linear));
                }
            }
            ChorStmt::Call {
                node,
                result,
                linear,
                ..
            } => {
                if let Some(r) = result {
                    env.vars
                        .insert(r.clone(), crate::ast::Located::new(node.clone(), *linear));
                }
            }
            ChorStmt::Send {
                value, dst, linear, ..
            } => {
                if let ChorExpr::Var(v) = value {
                    if let Some(entry) = env.vars.get_mut(v) {
                        if *linear || entry.linear {
                            entry.moved = true;
                        }
                        entry.node = dst.clone();
                    }
                }
            }
            ChorStmt::Match { scrutinee, arms } => {
                let at = scrutinee_node(scrutinee, &env);
                for arm in arms {
                    if let Some(src) = &at {
                        for node in touched_nodes(&arm.body) {
                            if &node != src && !tags.announced(src, &node) {
                                errors.push(koc_error(format!(
                                    "node `{node}` observes the choice made at `{src}` without a \
                                     preceding `send_tag` (arm `{}`)",
                                    arm.tag
                                )));
                            }
                        }
                    }
                    let mut inner = tags.clone();
                    check_body(&arm.body, &env, &mut inner, errors);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Arm, Located};

    fn base() -> ChorFn {
        ChorFn {
            name: "branching".into(),
            nodes: vec!["a".into(), "b".into()],
            params: vec![("x".into(), Located::new("a", false))],
            rets: vec![("a".into(), false), ("b".into(), false)],
            body: Vec::new(),
        }
    }

    fn remote_call(node: &str) -> ChorStmt {
        ChorStmt::Call {
            node: node.into(),
            target: "do_it".into(),
            args: vec![],
            result: None,
            linear: false,
        }
    }

    #[test]
    fn a_remote_observation_without_a_tag_is_e6002() {
        let mut f = base();
        f.body = vec![ChorStmt::Match {
            scrutinee: ChorExpr::Var("x".into()),
            arms: vec![Arm {
                tag: "Yes".into(),
                body: vec![remote_call("b")],
            }],
        }];
        let diags = check(&f);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, ErrorCode::ChorKoc);
        assert_eq!(diags[0].code.code(), "E6002");
        assert!(diags[0].message.contains('b'));
    }

    #[test]
    fn a_preceding_send_tag_satisfies_the_law() {
        let mut f = base();
        f.body = vec![
            ChorStmt::SendTag {
                tag: "Yes".into(),
                src: "a".into(),
                dst: "b".into(),
            },
            ChorStmt::Match {
                scrutinee: ChorExpr::Var("x".into()),
                arms: vec![Arm {
                    tag: "Yes".into(),
                    body: vec![remote_call("b")],
                }],
            },
        ];
        assert!(check(&f).is_empty());
    }

    #[test]
    fn a_tag_to_the_wrong_peer_does_not_count() {
        let mut f = base();
        f.body = vec![
            ChorStmt::SendTag {
                tag: "Yes".into(),
                src: "a".into(),
                dst: "c".into(),
            },
            ChorStmt::Match {
                scrutinee: ChorExpr::Var("x".into()),
                arms: vec![Arm {
                    tag: "Yes".into(),
                    body: vec![remote_call("b")],
                }],
            },
        ];
        assert_eq!(check(&f).len(), 1);
    }

    #[test]
    fn a_local_match_needs_no_tag() {
        let mut f = base();
        f.body = vec![ChorStmt::Match {
            scrutinee: ChorExpr::Var("x".into()),
            arms: vec![Arm {
                tag: "Yes".into(),
                body: vec![remote_call("a")],
            }],
        }];
        assert!(check(&f).is_empty());
    }

    #[test]
    fn touched_nodes_finds_remote_participants() {
        let body = vec![
            ChorStmt::Send {
                value: ChorExpr::Lit(1),
                src: "a".into(),
                dst: "b".into(),
                linear: false,
            },
            remote_call("c"),
        ];
        let t = touched_nodes(&body);
        assert_eq!(t.len(), 3);
        assert!(t.contains("c"));
    }
}
