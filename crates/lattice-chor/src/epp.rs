//! Endpoint projection (EPP), §9.
//!
//! One `fn` per node: a strand with its own fresh token. The projection injects
//! the `net` capability into every node that talks to a peer, keeps node-local
//! calls in the node that owns them, and turns each `send` into a `send` at the
//! source and a `recv` at the destination. Projections are re-verified in
//! `lattice-core`; EPP only has to preserve the interaction.

use crate::ast::{Arm, ChorExpr, ChorFn, ChorStmt, Node};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;

/// One operation in a local function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LocalOp {
    /// `send <to> <var>`: the value leaves this node.
    Send { to: Node, var: String },
    /// `recv <from>`: binds the value into `var`.
    Recv { from: Node, var: String },
    /// `send_tag <to> <tag>`.
    SendTag { to: Node, tag: String },
    /// `recv_tag <from> <tag>`: the peer learns the choice.
    RecvTag { from: Node, tag: String },
    /// A node-local call.
    Call { target: String, args: Vec<String> },
    /// A node-local branch; arms that are empty for this node are dropped.
    Match { arms: Vec<(String, Vec<LocalOp>)> },
    /// This node does nothing for the statement.
    Skip,
}

/// A projected (local) function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalFn {
    pub name: String,
    pub node: Node,
    pub params: Vec<(String, bool)>,
    pub ops: Vec<LocalOp>,
    pub rets: Vec<bool>,
    /// True when this node talks to a peer and therefore needs `&Cap[net]`.
    pub needs_net: bool,
}

impl LocalFn {
    /// The `eff` set the projection must declare.
    pub fn effects(&self) -> Vec<String> {
        if self.needs_net {
            vec!["net".to_string()]
        } else {
            Vec::new()
        }
    }
    pub fn sends(&self) -> usize {
        self.ops
            .iter()
            .filter(|o| matches!(o, LocalOp::Send { .. } | LocalOp::SendTag { .. }))
            .count()
    }
}

fn var_of(e: &ChorExpr) -> Option<String> {
    match e {
        ChorExpr::Var(v) => Some(v.clone()),
        _ => None,
    }
}

/// Project `f` onto `node`.
#[allow(clippy::result_large_err)] // Diagnostic is the crate-wide error type (§15)
pub fn project(f: &ChorFn, node: &Node) -> Result<LocalFn, Diagnostic> {
    if !f.nodes.contains(node) {
        return Err(Diagnostic::new(
            ErrorCode::ChorLocality,
            Span::dummy(),
            format!("`{node}` is not a node of `{}`", f.name),
        )
        .with_subcode("CHOR_LOCALITY"));
    }
    let mut ops = Vec::new();
    let mut needs_net = false;
    project_body(&f.body, node, &mut ops, &mut needs_net);
    let name = format!("{}_{}", f.name, node);
    Ok(LocalFn {
        name,
        node: node.clone(),
        params: f
            .params
            .iter()
            .filter(|(_, l)| &l.node == node)
            .map(|(n, l)| (n.clone(), l.linear))
            .collect(),
        ops,
        rets: f
            .rets
            .iter()
            .filter(|(n, _)| n == node)
            .map(|(_, linear)| *linear)
            .collect(),
        needs_net,
    })
}

fn project_body(body: &[ChorStmt], node: &Node, ops: &mut Vec<LocalOp>, net: &mut bool) {
    for s in body {
        match s {
            ChorStmt::Let { .. } => ops.push(LocalOp::Skip),
            ChorStmt::Send {
                value,
                src,
                dst,
                linear,
            } => {
                let var = var_of(value).unwrap_or_else(|| "<literal>".to_string());
                let _ = linear;
                if src == node {
                    ops.push(LocalOp::Send {
                        to: dst.clone(),
                        var,
                    });
                    *net = true;
                } else if dst == node {
                    ops.push(LocalOp::Recv {
                        from: src.clone(),
                        var,
                    });
                    *net = true;
                } else {
                    ops.push(LocalOp::Skip);
                }
            }
            ChorStmt::SendTag { tag, src, dst } => {
                if src == node {
                    ops.push(LocalOp::SendTag {
                        to: dst.clone(),
                        tag: tag.clone(),
                    });
                    *net = true;
                } else if dst == node {
                    ops.push(LocalOp::RecvTag {
                        from: src.clone(),
                        tag: tag.clone(),
                    });
                    *net = true;
                } else {
                    ops.push(LocalOp::Skip);
                }
            }
            ChorStmt::Call {
                node: at,
                target,
                args,
                ..
            } => {
                if at == node {
                    ops.push(LocalOp::Call {
                        target: target.clone(),
                        args: args.iter().filter_map(var_of).collect(),
                    });
                } else {
                    ops.push(LocalOp::Skip);
                }
            }
            ChorStmt::Match { arms, .. } => {
                let projected: Vec<(String, Vec<LocalOp>)> = arms
                    .iter()
                    .map(|Arm { tag, body }| {
                        let mut inner = Vec::new();
                        project_body(body, node, &mut inner, net);
                        (tag.clone(), inner)
                    })
                    .collect();
                // A match that is entirely `Skip` for this node stays `Skip`, so the
                // projection does not invent a branch it cannot observe.
                let all_skip = projected
                    .iter()
                    .all(|(_, ops)| ops.iter().all(|o| *o == LocalOp::Skip));
                if all_skip {
                    ops.push(LocalOp::Skip);
                } else {
                    ops.push(LocalOp::Match { arms: projected });
                }
            }
        }
    }
}

/// Project onto every declared node, in declaration order.
#[allow(clippy::result_large_err)] // Diagnostic is the crate-wide error type (§15)
pub fn project_all(f: &ChorFn) -> Result<Vec<LocalFn>, Diagnostic> {
    f.nodes.iter().map(|n| project(f, n)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Located;

    fn ping_pong() -> ChorFn {
        ChorFn {
            name: "ping_pong".into(),
            nodes: vec!["a".into(), "b".into()],
            params: vec![("ball".into(), Located::new("a", true))],
            rets: vec![("a".into(), true), ("b".into(), true)],
            body: vec![
                ChorStmt::Send {
                    value: ChorExpr::Var("ball".into()),
                    src: "a".into(),
                    dst: "b".into(),
                    linear: true,
                },
                ChorStmt::Call {
                    node: "b".into(),
                    target: "bounce".into(),
                    args: vec![ChorExpr::Var("ball".into())],
                    result: None,
                    linear: false,
                },
                ChorStmt::Send {
                    value: ChorExpr::Var("ball".into()),
                    src: "b".into(),
                    dst: "a".into(),
                    linear: true,
                },
            ],
        }
    }

    #[test]
    fn sends_become_send_and_recv_on_the_two_ends() {
        let f = ping_pong();
        let a = project(&f, &"a".to_string()).expect("project a");
        let b = project(&f, &"b".to_string()).expect("project b");
        assert_eq!(
            a.ops[0],
            LocalOp::Send {
                to: "b".into(),
                var: "ball".into()
            }
        );
        assert_eq!(
            b.ops[0],
            LocalOp::Recv {
                from: "a".into(),
                var: "ball".into()
            }
        );
        assert_eq!(
            a.ops[2],
            LocalOp::Recv {
                from: "b".into(),
                var: "ball".into()
            }
        );
        assert_eq!(
            b.ops[2],
            LocalOp::Send {
                to: "a".into(),
                var: "ball".into()
            }
        );
    }

    #[test]
    fn node_local_calls_stay_where_they_are() {
        let f = ping_pong();
        let a = project(&f, &"a".to_string()).unwrap();
        let b = project(&f, &"b".to_string()).unwrap();
        assert_eq!(a.ops[1], LocalOp::Skip);
        assert_eq!(
            b.ops[1],
            LocalOp::Call {
                target: "bounce".into(),
                args: vec!["ball".into()]
            }
        );
    }

    #[test]
    fn both_strands_get_the_net_capability_and_their_own_token() {
        let f = ping_pong();
        let a = project(&f, &"a".to_string()).unwrap();
        let b = project(&f, &"b".to_string()).unwrap();
        assert_eq!(a.effects(), vec!["net".to_string()]);
        assert_eq!(b.effects(), vec!["net".to_string()]);
        assert_eq!(a.name, "ping_pong_a");
        assert_eq!(b.name, "ping_pong_b");
        assert_eq!(a.params, vec![("ball".to_string(), true)]);
        assert!(
            b.params.is_empty(),
            "b receives the ball, it does not own it yet"
        );
    }

    #[test]
    fn a_projection_of_a_node_that_owns_nothing_is_empty_and_needs_no_net() {
        let f = ChorFn {
            name: "solo".into(),
            nodes: vec!["a".into(), "b".into()],
            params: vec![("x".into(), Located::new("a", false))],
            rets: vec![("a".into(), false), ("b".into(), false)],
            body: vec![ChorStmt::Call {
                node: "a".into(),
                target: "local".into(),
                args: vec![],
                result: None,
                linear: false,
            }],
        };
        let b = project(&f, &"b".to_string()).unwrap();
        assert!(b.effects().is_empty());
        assert_eq!(b.ops, vec![LocalOp::Skip]);
        assert_eq!(b.sends(), 0);
    }

    #[test]
    fn an_undeclared_node_cannot_be_projected() {
        let f = ping_pong();
        let d = project(&f, &"z".to_string()).expect_err("no such node");
        assert_eq!(d.code.code(), "E6001");
    }

    #[test]
    fn tags_project_to_both_ends() {
        let f = ChorFn {
            name: "tagged".into(),
            nodes: vec!["a".into(), "b".into()],
            params: Vec::new(),
            rets: vec![("a".into(), false), ("b".into(), false)],
            body: vec![ChorStmt::SendTag {
                tag: "Ok".into(),
                src: "a".into(),
                dst: "b".into(),
            }],
        };
        assert_eq!(
            project(&f, &"a".to_string()).unwrap().ops[0],
            LocalOp::SendTag {
                to: "b".into(),
                tag: "Ok".into()
            }
        );
        assert_eq!(
            project(&f, &"b".to_string()).unwrap().ops[0],
            LocalOp::RecvTag {
                from: "a".into(),
                tag: "Ok".into()
            }
        );
    }

    #[test]
    fn project_all_covers_every_node_in_order() {
        let f = ping_pong();
        let all = project_all(&f).unwrap();
        assert_eq!(all.len(), 2);
        assert_eq!(all[0].node, "a");
        assert_eq!(all[1].node, "b");
    }
}
