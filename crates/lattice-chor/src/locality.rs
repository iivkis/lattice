//! Law 1: node locality, `E6001` (§9).
//!
//! Strictly typed locations: a `T@a` value used at `b ≠ a` is an error unless it
//! has crossed by `send`. Provenance is compositional — a call's result inherits
//! the call's node, not the name of anything.

use crate::ast::{ChorExpr, ChorFn, ChorStmt, Located, Node};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use std::collections::BTreeMap;

/// Where everything is.
#[derive(Clone, Debug, Default)]
pub struct Env {
    pub vars: BTreeMap<String, Located>,
    /// The declared nodes, so a statement naming an undeclared node is caught.
    pub nodes: Vec<Node>,
    pub errors: Vec<Diagnostic>,
}

fn locality_error(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::ChorLocality, Span::dummy(), msg).with_subcode("CHOR_LOCALITY")
}

impl Env {
    pub fn get(&self, name: &str) -> Option<&Located> {
        self.vars.get(name)
    }

    /// The single node an expression lives at, or `E6001` when it mixes nodes.
    pub fn location_of(&mut self, e: &ChorExpr) -> Option<String> {
        match e {
            // A literal is location-free; it is materialised where it is used.
            ChorExpr::Lit(_) => None,
            ChorExpr::Var(v) => match self.vars.get(v) {
                Some(l) => Some(l.node.clone()),
                None => {
                    self.errors
                        .push(locality_error(format!("`{v}` is not bound at any node")));
                    None
                }
            },
            ChorExpr::Call { node, args, .. } => {
                for a in args {
                    if let Some(l) = self.location_of(a) {
                        if &l != node {
                            self.errors.push(locality_error(format!(
                                "argument at `{l}` passed to a call at `{node}`: a call is node-local"
                            )));
                        }
                    }
                }
                Some(node.clone())
            }
        }
    }
}

/// Walk the choreography and check every use-site.
pub fn check(f: &ChorFn) -> Vec<Diagnostic> {
    let mut env = Env {
        nodes: f.nodes.clone(),
        ..Env::default()
    };
    for (name, loc) in &f.params {
        env.vars.insert(name.clone(), loc.clone());
    }
    // Declared nodes must exist.
    for (name, loc) in &f.params {
        if !f.nodes.contains(&loc.node) {
            env.errors.push(locality_error(format!(
                "parameter `{name}` is located at `{}`, which is not a declared node",
                loc.node
            )));
        }
    }
    walk(&f.body, Some(&f.nodes[0].clone()), &mut env);
    for (node, _) in &f.rets {
        if !f.nodes.contains(node) {
            env.errors.push(locality_error(format!(
                "return component located at `{node}`, which is not a declared node"
            )));
        }
    }
    env.errors
}

/// Walk a statement list. `here` is the node the statements run at, when the
/// enclosing construct fixes one (a chor body runs at every node).
pub fn walk(body: &[ChorStmt], here: Option<&String>, env: &mut Env) {
    for s in body {
        match s {
            ChorStmt::Let { name, expr, linear } => {
                let node = env.location_of(expr).or_else(|| here.cloned());
                match node {
                    Some(n) => {
                        // Re-binding a moved value is fine; re-binding a live one is
                        // shadowing, not an error.
                        env.vars.insert(name.clone(), Located::new(n, *linear));
                    }
                    None => env.errors.push(locality_error(format!(
                        "cannot place `{name}`: no node for its initialiser"
                    ))),
                }
            }
            ChorStmt::Send {
                value,
                src,
                dst,
                linear,
            } => {
                for n in [src, dst] {
                    if !env.nodes.contains(n) {
                        env.errors.push(locality_error(format!(
                            "`send` names `{n}`, which is not a declared node"
                        )));
                    }
                }
                let loc = env.location_of(value);
                match loc {
                    Some(l) if &l == dst => env.errors.push(locality_error(format!(
                        "`send` from `{src}` to `{dst}` where the value already lives at `{dst}`"
                    ))),
                    Some(l) if &l != src => env.errors.push(locality_error(format!(
                        "`send` from `{src}` where the value lives at `{l}`"
                    ))),
                    _ => {}
                }
                // The value crosses: a linear one is consumed at `src` and
                // re-materialised at `dst`; a `Copy` one exists at both.
                if let ChorExpr::Var(v) = value {
                    if let Some(entry) = env.vars.get_mut(v) {
                        if *linear || entry.linear {
                            entry.moved = true;
                        }
                        entry.node = dst.clone();
                    }
                }
            }
            ChorStmt::SendTag { src, dst, .. } => {
                for n in [src, dst] {
                    if !env.nodes.contains(n) {
                        env.errors.push(locality_error(format!(
                            "`send_tag` names `{n}`, which is not a declared node"
                        )));
                    }
                }
            }
            ChorStmt::Match { scrutinee, arms } => {
                let at = env.location_of(scrutinee).or_else(|| here.cloned());
                for arm in arms {
                    let mut inner = env.clone();
                    walk(&arm.body, at.as_ref(), &mut inner);
                    // Branch-local bindings do not escape the match.
                    env.errors.extend(inner.errors);
                }
            }
            ChorStmt::Call {
                node,
                args,
                result,
                linear,
                ..
            } => {
                for a in args {
                    if let Some(l) = env.location_of(a) {
                        if &l != node {
                            env.errors.push(locality_error(format!(
                                "argument at `{l}` passed to `{node}`-local call"
                            )));
                        }
                    }
                }
                if let Some(r) = result {
                    env.vars
                        .insert(r.clone(), Located::new(node.clone(), *linear));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Arm, ChorFn};

    fn base() -> ChorFn {
        ChorFn {
            name: "ping".into(),
            nodes: vec!["a".into(), "b".into()],
            params: vec![("x".into(), Located::new("a", true))],
            rets: vec![("a".into(), true), ("b".into(), true)],
            body: Vec::new(),
        }
    }

    #[test]
    fn using_a_value_at_another_node_is_e6001() {
        let mut f = base();
        f.body = vec![ChorStmt::Call {
            node: "b".into(),
            target: "use_x".into(),
            args: vec![ChorExpr::Var("x".into())],
            result: None,
            linear: false,
        }];
        let diags = check(&f);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, ErrorCode::ChorLocality);
        assert_eq!(diags[0].code.code(), "E6001");
    }

    #[test]
    fn sending_moves_the_value_to_the_peer() {
        let mut f = base();
        f.body = vec![
            ChorStmt::Send {
                value: ChorExpr::Var("x".into()),
                src: "a".into(),
                dst: "b".into(),
                linear: true,
            },
            ChorStmt::Call {
                node: "b".into(),
                target: "use_x".into(),
                args: vec![ChorExpr::Var("x".into())],
                result: None,
                linear: false,
            },
        ];
        assert!(check(&f).is_empty(), "after the send the value is at `b`");
    }

    #[test]
    fn a_call_result_inherits_the_call_node() {
        let mut f = base();
        f.body = vec![ChorStmt::Call {
            node: "a".into(),
            target: "compute".into(),
            args: vec![],
            result: Some("y".into()),
            linear: false,
        }];
        assert!(check(&f).is_empty());
        let mut env = Env {
            nodes: f.nodes.clone(),
            ..Env::default()
        };
        for (n, l) in &f.params {
            env.vars.insert(n.clone(), l.clone());
        }
        walk(&f.body, None, &mut env);
        assert_eq!(env.get("y").map(|l| l.node.clone()), Some("a".to_string()));
    }

    #[test]
    fn a_parameter_at_an_undeclared_node_is_rejected() {
        let mut f = base();
        f.params.push(("z".into(), Located::new("c", false)));
        let diags = check(&f);
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("not a declared node"));
    }

    #[test]
    fn a_match_binds_only_inside_its_arms() {
        let mut f = base();
        f.body = vec![ChorStmt::Match {
            scrutinee: ChorExpr::Var("x".into()),
            arms: vec![Arm {
                tag: "Ok".into(),
                body: vec![ChorStmt::Let {
                    name: "tmp".into(),
                    expr: ChorExpr::Lit(1),
                    linear: false,
                }],
            }],
        }];
        assert!(check(&f).is_empty());
    }
}
