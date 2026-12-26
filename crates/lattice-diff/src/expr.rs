//! The differentiable expression graph (§10).
//!
//! It is deliberately small: scalars and vectors (`Vec<f64>`), the operations the
//! spec names, and an explicit `Select` node whose condition is *not*
//! differentiated. Anything with a kink or a non-differentiable cast is a
//! `NondiffReason`, reported as `E6004/DIFF_TARGET`, never approximated.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;

/// Why a construct cannot be differentiated in the current specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NondiffReason {
    /// `floor`/`ceil`/`trunc`/`round`: derivative 0 a.e., undefined at kinks.
    Kink(String),
    /// float ↔ int casts are not differentiated.
    Cast,
    /// A comparison feeding control flow into the differentiated value.
    ControlFlow,
    /// An impure or effectful target.
    Impure(String),
    /// A capturing closure.
    Capture,
}

impl NondiffReason {
    pub fn message(&self) -> String {
        match self {
            NondiffReason::Kink(op) => format!(
                "`{op}` is not differentiable in 3.0.6: its derivative is 0 a.e. and \
                 undefined at the kinks; split the function at a declared boundary"
            ),
            NondiffReason::Cast => "float↔int casts are not differentiable in 3.0.6".to_string(),
            NondiffReason::ControlFlow => {
                "a comparison feeding control flow into the differentiated value is not \
                 differentiable in 3.0.6"
                    .to_string()
            }
            NondiffReason::Impure(target) => {
                format!("`{target}` is impure or effectful and cannot be a diff target")
            }
            NondiffReason::Capture => {
                "only captureless pure closures are differentiable".to_string()
            }
        }
    }

    pub fn diagnostic(&self) -> Diagnostic {
        Diagnostic::new(ErrorCode::DiffTarget, Span::dummy(), self.message())
            .with_subcode("DIFF_TARGET")
    }
}

/// A differentiation error.
#[derive(Clone, Debug, PartialEq)]
pub enum DiffError {
    Nondiff(NondiffReason),
    /// A tensor/`grad` shape mismatch (`E6003`).
    Shape {
        expected: Vec<usize>,
        found: Vec<usize>,
    },
    /// A parameter index that the graph does not have.
    NoSuchParam {
        index: usize,
        params: usize,
    },
    /// A branch condition that is not a constant at differentiation time.
    AmbiguousBranch,
}

impl DiffError {
    pub fn diagnostic(&self) -> Diagnostic {
        match self {
            DiffError::Nondiff(r) => r.diagnostic(),
            DiffError::Shape { expected, found } => Diagnostic::new(
                ErrorCode::ChorShape,
                Span::dummy(),
                format!("shape mismatch: grad {found:?} vs value {expected:?}"),
            )
            .with_subcode("SHAPE"),
            DiffError::NoSuchParam { index, params } => Diagnostic::new(
                ErrorCode::DiffTarget,
                Span::dummy(),
                format!("parameter {index} does not exist (the function has {params})"),
            )
            .with_subcode("DIFF_TARGET"),
            DiffError::AmbiguousBranch => Diagnostic::new(
                ErrorCode::DiffTarget,
                Span::dummy(),
                "control flow into a differentiated value cannot be differentiated",
            )
            .with_subcode("CONTROL_FLOW"),
        }
    }
}

/// A differentiable expression.
#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Const(f64),
    /// A whole parameter.
    Param(usize),
    /// Element `index` of a parameter.
    ParamElem(usize, usize),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    Sqrt(Box<Expr>),
    Exp(Box<Expr>),
    Ln(Box<Expr>),
    /// `a·b + c`, one rounding: the `FMA` rule.
    Fma(Box<Expr>, Box<Expr>, Box<Expr>),
    /// Element-wise sum of the operands; `fold`'s VJP is a `fold` of grads.
    Sum(Vec<Expr>),
    /// `matmul`: `(m×k)·(k×n)`.
    MatMul(Box<Expr>, Box<Expr>),
    /// `reshape`: a no-op for the VJP that still checks the shape (`E6003`).
    /// Both shapes are part of the graph, so the check is a property of the
    /// program, not of the run.
    Reshape {
        inner: Box<Expr>,
        from: Vec<usize>,
        to: Vec<usize>,
    },
    /// The branch VJP follows the branch the primal took; the condition is not
    /// differentiated. A nonzero condition takes `then`.
    Select {
        cond: Box<Expr>,
        then: Box<Expr>,
        els: Box<Expr>,
    },
    /// A construct the spec excludes. Kept in the graph so it can be *rejected*
    /// with a precise reason instead of being dropped.
    Nondiff(NondiffReason),
}

impl Expr {
    #[allow(clippy::should_implement_trait)] // constructor, not the std operator
    pub fn add(a: Expr, b: Expr) -> Expr {
        Expr::Add(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)] // constructor, not the std operator
    pub fn sub(a: Expr, b: Expr) -> Expr {
        Expr::Sub(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)] // constructor, not the std operator
    pub fn mul(a: Expr, b: Expr) -> Expr {
        Expr::Mul(Box::new(a), Box::new(b))
    }
    #[allow(clippy::should_implement_trait)] // constructor, not the std operator
    pub fn div(a: Expr, b: Expr) -> Expr {
        Expr::Div(Box::new(a), Box::new(b))
    }
    pub fn sqrt(a: Expr) -> Expr {
        Expr::Sqrt(Box::new(a))
    }
    pub fn exp(a: Expr) -> Expr {
        Expr::Exp(Box::new(a))
    }
    pub fn ln(a: Expr) -> Expr {
        Expr::Ln(Box::new(a))
    }
    #[allow(clippy::should_implement_trait)] // constructor, not the std operator
    pub fn neg(a: Expr) -> Expr {
        Expr::Neg(Box::new(a))
    }

    /// Whether every leaf of the graph is differentiable.
    pub fn check_differentiable(&self) -> Result<(), DiffError> {
        match self {
            Expr::Nondiff(r) => Err(DiffError::Nondiff(r.clone())),
            Expr::Const(_) | Expr::Param(_) | Expr::ParamElem(..) => Ok(()),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::MatMul(a, b) => {
                a.check_differentiable()?;
                b.check_differentiable()
            }
            Expr::Fma(a, b, c) => {
                a.check_differentiable()?;
                b.check_differentiable()?;
                c.check_differentiable()
            }
            Expr::Neg(a) | Expr::Sqrt(a) | Expr::Exp(a) | Expr::Ln(a) => a.check_differentiable(),
            Expr::Reshape { inner, from, to } => {
                let count = |s: &[usize]| s.iter().product::<usize>();
                if count(from) != count(to) {
                    return Err(DiffError::Shape {
                        expected: from.clone(),
                        found: to.clone(),
                    });
                }
                inner.check_differentiable()
            }
            Expr::Sum(xs) => {
                for x in xs {
                    x.check_differentiable()?;
                }
                Ok(())
            }
            Expr::Select { then, els, .. } => {
                // The condition is not differentiated, but a non-constant
                // condition feeding the value is a control-flow dependence.
                then.check_differentiable()?;
                els.check_differentiable()
            }
        }
    }

    /// How many parameters the graph can reference.
    pub fn arity(&self) -> usize {
        fn walk(e: &Expr, hi: &mut usize) {
            match e {
                Expr::Param(i) | Expr::ParamElem(i, _) => *hi = (*hi).max(i + 1),
                Expr::Const(_) | Expr::Nondiff(_) => {}
                Expr::Add(a, b)
                | Expr::Sub(a, b)
                | Expr::Mul(a, b)
                | Expr::Div(a, b)
                | Expr::MatMul(a, b) => {
                    walk(a, hi);
                    walk(b, hi);
                }
                Expr::Fma(a, b, c) => {
                    walk(a, hi);
                    walk(b, hi);
                    walk(c, hi);
                }
                Expr::Neg(a) | Expr::Sqrt(a) | Expr::Exp(a) | Expr::Ln(a) => walk(a, hi),
                Expr::Reshape { inner, .. } => walk(inner, hi),
                Expr::Sum(xs) => {
                    for x in xs {
                        walk(x, hi);
                    }
                }
                Expr::Select { cond, then, els } => {
                    walk(cond, hi);
                    walk(then, hi);
                    walk(els, hi);
                }
            }
        }
        let mut hi = 0;
        walk(self, &mut hi);
        hi
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kinks_are_rejected_with_e6004() {
        let e = Expr::add(
            Expr::Param(0),
            Expr::Nondiff(NondiffReason::Kink("floor".into())),
        );
        let err = e
            .check_differentiable()
            .expect_err("floor is not differentiable");
        assert_eq!(err.diagnostic().code, ErrorCode::DiffTarget);
        assert_eq!(err.diagnostic().code.code(), "E6004");
        match err {
            DiffError::Nondiff(NondiffReason::Kink(op)) => assert_eq!(op, "floor"),
            other => panic!("expected a kink, got {other:?}"),
        }
    }

    #[test]
    fn casts_and_control_flow_are_rejected() {
        for r in [
            NondiffReason::Cast,
            NondiffReason::ControlFlow,
            NondiffReason::Impure("sql::exec".into()),
            NondiffReason::Capture,
        ] {
            let err = Expr::Nondiff(r.clone())
                .check_differentiable()
                .expect_err("must reject");
            assert_eq!(err.diagnostic().subcode, Some("DIFF_TARGET"));
        }
    }

    #[test]
    fn arity_counts_parameters() {
        let e = Expr::add(Expr::Param(0), Expr::mul(Expr::Param(2), Expr::Const(3.0)));
        assert_eq!(e.arity(), 3);
        assert_eq!(Expr::Const(1.0).arity(), 0);
    }

    #[test]
    fn shape_errors_are_e6003() {
        let d = DiffError::Shape {
            expected: vec![2, 3],
            found: vec![3, 2],
        }
        .diagnostic();
        assert_eq!(d.code.code(), "E6003");
    }
}
