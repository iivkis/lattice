//! The choreography surface: typed locations, statements, and returns (§9).

/// A node (participant) of a choreography.
pub type Node = String;

/// A value at a location. Provenance is compositional: a value is at exactly one
/// node, and it only changes node by crossing a `send`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located {
    pub node: Node,
    /// `true` for `own`/linear types, whose crossing consumes the source copy.
    pub linear: bool,
    /// `true` once the value has crossed; a second use is a linearity error.
    pub moved: bool,
}

impl Located {
    pub fn new(node: impl Into<Node>, linear: bool) -> Located {
        Located {
            node: node.into(),
            linear,
            moved: false,
        }
    }
    pub fn copy_at(node: impl Into<Node>) -> Located {
        Located::new(node, false)
    }
}

/// A choreography expression: a variable, a literal, or a node-local call.
#[derive(Clone, Debug, PartialEq)]
pub enum ChorExpr {
    Var(String),
    /// A literal is un-located until it is used; a literal at a node is a copy.
    Lit(i64),
    /// A node-local call. The arguments' locations must all equal `node`.
    Call {
        node: Node,
        target: String,
        args: Vec<ChorExpr>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub tag: String,
    pub body: Vec<ChorStmt>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ChorStmt {
    /// `let x = e`, at the location of `e`.
    Let {
        name: String,
        expr: ChorExpr,
        linear: bool,
    },
    /// `send v@src -> dst`, which returns `Result[T@dst, (own T@src, NetErr)]` for
    /// linear `T` and `Result[T@dst, NetErr]` for `Copy`.
    Send {
        value: ChorExpr,
        src: Node,
        dst: Node,
        linear: bool,
    },
    /// `send_tag Tag @src -> dst`, the only way a remote branch may learn a choice.
    SendTag { tag: String, src: Node, dst: Node },
    /// `match e { … }` performed at the location of `e`.
    Match { scrutinee: ChorExpr, arms: Vec<Arm> },
    /// A call performed at `node`; `result` names the value it returns.
    Call {
        node: Node,
        target: String,
        args: Vec<ChorExpr>,
        result: Option<String>,
        linear: bool,
    },
}

/// A global interaction.
#[derive(Clone, Debug, PartialEq)]
pub struct ChorFn {
    pub name: String,
    /// The declared participants, in order.
    pub nodes: Vec<Node>,
    /// `(name, location, linear)`.
    pub params: Vec<(String, Located)>,
    /// `(node, linear)` components of the return tuple. Each node owning nothing
    /// returns a `()` component.
    pub rets: Vec<(Node, bool)>,
    pub body: Vec<ChorStmt>,
}

impl ChorFn {
    /// The declared node names, in declaration order.
    pub fn node_names(&self) -> Vec<Node> {
        self.nodes.clone()
    }

    /// The nodes that own at least one return component.
    pub fn returning_nodes(&self) -> Vec<Node> {
        let mut out: Vec<Node> = Vec::new();
        for (n, _) in &self.rets {
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn locations_are_typed_values() {
        let l = Located::copy_at("a");
        assert_eq!(l.node, "a");
        assert!(!l.linear);
        assert!(!l.moved);
        let l = Located::new("b", true);
        assert!(l.linear);
    }

    #[test]
    fn returning_nodes_are_deduplicated_in_order() {
        let f = ChorFn {
            name: "f".into(),
            nodes: vec!["a".into(), "b".into()],
            params: Vec::new(),
            rets: vec![("b".into(), false), ("a".into(), true), ("b".into(), false)],
            body: Vec::new(),
        };
        assert_eq!(f.returning_nodes(), vec!["b".to_string(), "a".to_string()]);
    }
}
