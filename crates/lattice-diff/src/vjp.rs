//! Reverse-mode VJP over [`Expr`] (§10).
//!
//! Forward pass builds a tape of primal values (needed for `x·y`, `x/y`,
//! `sqrt`, `exp`, `ln` and for the branch a `Select` took); the reverse pass
//! accumulates cotangents over the tape in reverse order. Every rule is the
//! symbolic derivative, so under `--fp-mode strict` the result *is* the exact
//! derivative of the strict semantics.

use crate::expr::{DiffError, Expr};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;

/// A failure while evaluating.
#[derive(Clone, Debug, PartialEq)]
pub enum EvalError {
    /// Division by zero, `ln` of a non-positive number, `sqrt` of a negative one.
    Domain(String),
    /// The branch condition was not a constant.
    Branch,
    Diff(DiffError),
}

impl EvalError {
    pub fn diagnostic(&self) -> Diagnostic {
        match self {
            EvalError::Domain(m) => {
                Diagnostic::new(ErrorCode::DiffTarget, Span::dummy(), m.clone())
                    .with_subcode("DOMAIN")
            }
            EvalError::Branch => Diagnostic::new(
                ErrorCode::DiffTarget,
                Span::dummy(),
                "the differentiated branch condition is not known at compile time",
            )
            .with_subcode("CONTROL_FLOW"),
            EvalError::Diff(d) => d.diagnostic(),
        }
    }
}

impl From<DiffError> for EvalError {
    fn from(d: DiffError) -> EvalError {
        EvalError::Diff(d)
    }
}

/// A tape node: the expression, its primal value, and the cotangent accumulator.
struct Node {
    expr: Expr,
    value: f64,
    adjoint: f64,
    /// Tape indices of this node's children, in operand order. Storing them is
    /// what keeps the reverse pass correct for non-contiguous subtrees.
    children: Vec<usize>,
}

/// Evaluate `e` at `params`.
pub fn eval(e: &Expr, params: &[f64]) -> Result<f64, EvalError> {
    match e {
        Expr::Const(c) => Ok(*c),
        Expr::Param(i) => params
            .get(*i)
            .copied()
            .ok_or(EvalError::Diff(DiffError::NoSuchParam {
                index: *i,
                params: params.len(),
            })),
        Expr::ParamElem(i, _) => {
            params
                .get(*i)
                .copied()
                .ok_or(EvalError::Diff(DiffError::NoSuchParam {
                    index: *i,
                    params: params.len(),
                }))
        }
        Expr::Add(a, b) => Ok(eval(a, params)? + eval(b, params)?),
        Expr::Sub(a, b) => Ok(eval(a, params)? - eval(b, params)?),
        Expr::Mul(a, b) => Ok(eval(a, params)? * eval(b, params)?),
        Expr::Div(a, b) => {
            let d = eval(b, params)?;
            if d == 0.0 {
                return Err(EvalError::Domain("division by zero".into()));
            }
            Ok(eval(a, params)? / d)
        }
        Expr::Neg(a) => Ok(-eval(a, params)?),
        Expr::Sqrt(a) => {
            let v = eval(a, params)?;
            if v < 0.0 {
                return Err(EvalError::Domain("sqrt of a negative value".into()));
            }
            Ok(v.sqrt())
        }
        Expr::Exp(a) => Ok(eval(a, params)?.exp()),
        Expr::Ln(a) => {
            let v = eval(a, params)?;
            if v <= 0.0 {
                return Err(EvalError::Domain("ln of a non-positive value".into()));
            }
            Ok(v.ln())
        }
        Expr::Fma(a, b, c) => Ok(eval(a, params)?.mul_add(eval(b, params)?, eval(c, params)?)),
        Expr::Sum(xs) => {
            let mut s = 0.0;
            for x in xs {
                s += eval(x, params)?;
            }
            Ok(s)
        }
        Expr::MatMul(..) => Err(EvalError::Domain(
            "tensors are differentiated by `vjp_matmul`, not by the scalar evaluator".into(),
        )),
        Expr::Reshape { inner, to, .. } => {
            if to.iter().product::<usize>() == 1 {
                eval(inner, params)
            } else {
                Err(EvalError::Domain(
                    "tensors are differentiated by `vjp_matmul`, not by the scalar evaluator"
                        .into(),
                ))
            }
        }
        Expr::Select { cond, then, els } => match eval(cond, params)? {
            c if c != 0.0 => eval(then, params),
            _ => eval(els, params),
        },
        Expr::Nondiff(r) => Err(EvalError::Diff(DiffError::Nondiff(r.clone()))),
    }
}

fn seed(tape: &mut Vec<Node>, e: &Expr, params: &[f64]) -> Result<usize, EvalError> {
    // Post-order: children first, so the reverse pass can walk the tape backwards.
    let mut child_idx = Vec::new();
    match e {
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::MatMul(a, b) => {
            child_idx.push(seed(tape, a, params)?);
            child_idx.push(seed(tape, b, params)?);
        }
        Expr::Fma(a, b, c) => {
            child_idx.push(seed(tape, a, params)?);
            child_idx.push(seed(tape, b, params)?);
            child_idx.push(seed(tape, c, params)?);
        }
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Exp(a) | Expr::Ln(a) => {
            child_idx.push(seed(tape, a, params)?);
        }
        Expr::Reshape { inner, .. } => {
            child_idx.push(seed(tape, inner, params)?);
        }
        Expr::Sum(xs) => {
            for x in xs {
                child_idx.push(seed(tape, x, params)?);
            }
        }
        Expr::Select { cond, then, els } => {
            let c = seed(tape, cond, params)?;
            let taken = if eval(cond, params)? != 0.0 {
                then
            } else {
                els
            };
            let t = seed(tape, taken, params)?;
            child_idx.push(c);
            child_idx.push(t);
        }
        Expr::Const(_) | Expr::Param(_) | Expr::ParamElem(..) | Expr::Nondiff(_) => {}
    }
    let value = eval_leaf(e, params, &child_idx, tape)?;
    tape.push(Node {
        expr: e.clone(),
        value,
        adjoint: 0.0,
        children: child_idx,
    });
    Ok(tape.len() - 1)
}

fn eval_leaf(
    e: &Expr,
    params: &[f64],
    child_idx: &[usize],
    tape: &[Node],
) -> Result<f64, EvalError> {
    let v = |i: usize| tape[child_idx[i]].value;
    Ok(match e {
        Expr::Const(c) => *c,
        Expr::Param(i) | Expr::ParamElem(i, _) => {
            params
                .get(*i)
                .copied()
                .ok_or(EvalError::Diff(DiffError::NoSuchParam {
                    index: *i,
                    params: params.len(),
                }))?
        }
        Expr::Add(..) => v(0) + v(1),
        Expr::Sub(..) => v(0) - v(1),
        Expr::Mul(..) => v(0) * v(1),
        Expr::Div(..) => {
            if v(1) == 0.0 {
                return Err(EvalError::Domain("division by zero".into()));
            }
            v(0) / v(1)
        }
        Expr::Neg(..) => -v(0),
        Expr::Sqrt(..) => {
            if v(0) < 0.0 {
                return Err(EvalError::Domain("sqrt of a negative value".into()));
            }
            v(0).sqrt()
        }
        Expr::Exp(..) => v(0).exp(),
        Expr::Ln(..) => {
            if v(0) <= 0.0 {
                return Err(EvalError::Domain("ln of a non-positive value".into()));
            }
            v(0).ln()
        }
        Expr::Fma(..) => v(0).mul_add(v(1), v(2)),
        Expr::Sum(..) => (0..child_idx.len()).map(v).sum(),
        Expr::MatMul(..) => {
            return Err(EvalError::Domain(
                "tensors are differentiated by `vjp_matmul`".into(),
            ))
        }
        Expr::Reshape { to, .. } => {
            if to.iter().product::<usize>() == 1 {
                v(0)
            } else {
                return Err(EvalError::Domain(
                    "tensors are differentiated by `vjp_matmul`".into(),
                ));
            }
        }
        Expr::Select { .. } => v(1),
        Expr::Nondiff(r) => return Err(EvalError::Diff(DiffError::Nondiff(r.clone()))),
    })
}

/// The vector-Jacobian product: `∂e/∂params` applied to the cotangent 1.
pub fn vjp(e: &Expr, params: &[f64]) -> Result<Vec<f64>, EvalError> {
    e.check_differentiable()?;
    let mut tape = Vec::new();
    let root = seed(&mut tape, e, params)?;
    tape[root].adjoint = 1.0;
    let mut grads = vec![0.0; params.len()];
    for i in (0..tape.len()).rev() {
        let (expr, adj) = (tape[i].expr.clone(), tape[i].adjoint);
        if adj == 0.0 {
            continue;
        }
        let kids = tape[i].children.clone();
        let value_of = |j: usize| -> f64 { kids.get(j).map(|k| tape[*k].value).unwrap_or(0.0) };
        let mut bumps: Vec<(usize, f64)> = Vec::new();
        match &expr {
            Expr::Param(p) | Expr::ParamElem(p, _) => {
                if *p < grads.len() {
                    grads[*p] += adj;
                }
            }
            Expr::Add(..) => {
                bumps.push((0, adj));
                bumps.push((1, adj));
            }
            Expr::Sub(..) => {
                bumps.push((0, adj));
                bumps.push((1, -adj));
            }
            Expr::Mul(..) => {
                bumps.push((0, adj * value_of(1)));
                bumps.push((1, adj * value_of(0)));
            }
            Expr::Div(..) => {
                let d = value_of(1);
                bumps.push((0, adj / d));
                bumps.push((1, -adj * value_of(0) / (d * d)));
            }
            Expr::Neg(..) => bumps.push((0, -adj)),
            Expr::Sqrt(..) => {
                let s = value_of(0).sqrt();
                if s == 0.0 {
                    return Err(EvalError::Domain(
                        "sqrt derivative at 0 is unbounded".into(),
                    ));
                }
                bumps.push((0, adj / (2.0 * s)));
            }
            Expr::Exp(..) => bumps.push((0, adj * value_of(0).exp())),
            Expr::Ln(..) => bumps.push((0, adj / value_of(0))),
            Expr::Fma(..) => {
                bumps.push((0, adj * value_of(1)));
                bumps.push((1, adj * value_of(0)));
                bumps.push((2, adj));
            }
            Expr::Sum(..) => {
                for j in 0..kids.len() {
                    bumps.push((j, adj));
                }
            }
            Expr::Select { .. } => {
                // Only the taken branch carries the cotangent; the condition's
                // child slot is skipped.
                bumps.push((1, adj));
            }
            Expr::Reshape { .. } => bumps.push((0, adj)),
            Expr::Const(_) | Expr::Nondiff(_) | Expr::MatMul(..) => {}
        }
        for (j, b) in bumps {
            if let Some(k) = kids.get(j) {
                tape[*k].adjoint += b;
            }
        }
    }
    Ok(grads)
}

/// Central difference with step `h`, for the conformance suite (§10, §11.3).
pub fn central_difference(
    e: &Expr,
    params: &[f64],
    param: usize,
    h: f64,
) -> Result<f64, EvalError> {
    let mut up = params.to_vec();
    let mut down = params.to_vec();
    if param >= up.len() {
        return Err(EvalError::Diff(DiffError::NoSuchParam {
            index: param,
            params: up.len(),
        }));
    }
    up[param] += h;
    down[param] -= h;
    Ok((eval(e, &up)? - eval(e, &down)?) / (2.0 * h))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::within_fast_tolerance;

    #[test]
    fn the_derivative_of_x_squared_is_exactly_two_x() {
        let e = Expr::mul(Expr::Param(0), Expr::Param(0));
        assert_eq!(vjp(&e, &[3.0]).unwrap(), vec![6.0]);
        assert_eq!(vjp(&e, &[-2.5]).unwrap(), vec![-5.0]);
    }

    #[test]
    fn a_product_of_parameters_gives_the_other_factor() {
        let e = Expr::mul(Expr::Param(0), Expr::Param(1));
        assert_eq!(vjp(&e, &[2.0, 5.0]).unwrap(), vec![5.0, 2.0]);
    }

    #[test]
    fn a_quotient_uses_the_quotient_rule() {
        let e = Expr::div(Expr::Param(0), Expr::Param(1));
        let g = vjp(&e, &[6.0, 3.0]).unwrap();
        assert!((g[0] - 1.0 / 3.0).abs() < 1e-12);
        assert!((g[1] + 6.0 / 9.0).abs() < 1e-12);
    }

    #[test]
    fn elementary_functions_have_their_symbolic_derivatives() {
        let e = Expr::sqrt(Expr::Param(0));
        assert!((vjp(&e, &[16.0]).unwrap()[0] - 0.125).abs() < 1e-12);
        let e = Expr::exp(Expr::Param(0));
        assert!((vjp(&e, &[0.0]).unwrap()[0] - 1.0).abs() < 1e-12);
        let e = Expr::ln(Expr::Param(0));
        assert!((vjp(&e, &[2.0]).unwrap()[0] - 0.5).abs() < 1e-12);
        let e = Expr::neg(Expr::Param(0));
        assert_eq!(vjp(&e, &[7.0]).unwrap(), vec![-1.0]);
    }

    #[test]
    fn fma_is_differentiated_once() {
        let e = Expr::Fma(
            Box::new(Expr::Param(0)),
            Box::new(Expr::Param(1)),
            Box::new(Expr::Param(2)),
        );
        assert_eq!(vjp(&e, &[2.0, 3.0, 4.0]).unwrap(), vec![3.0, 2.0, 1.0]);
    }

    #[test]
    fn a_reduction_sums_its_cotangents() {
        let e = Expr::Sum(vec![
            Expr::mul(Expr::Param(0), Expr::Const(2.0)),
            Expr::mul(Expr::Param(0), Expr::Const(3.0)),
            Expr::mul(Expr::Param(1), Expr::Const(1.0)),
        ]);
        assert_eq!(vjp(&e, &[1.0, 1.0]).unwrap(), vec![5.0, 1.0]);
    }

    #[test]
    fn a_branch_derivative_follows_the_branch_that_ran() {
        // f(x) = if x ≠ 1 { x*x } else { 3*x }; the `Select` condition is
        // "nonzero takes `then`", and only the branch that ran is differentiated.
        let e = Expr::Select {
            cond: Box::new(Expr::sub(Expr::Param(0), Expr::Const(1.0))),
            then: Box::new(Expr::mul(Expr::Param(0), Expr::Param(0))),
            els: Box::new(Expr::mul(Expr::Param(0), Expr::Const(3.0))),
        };
        assert_eq!(vjp(&e, &[2.0]).unwrap(), vec![4.0], "the `then` branch");
        assert_eq!(vjp(&e, &[1.0]).unwrap(), vec![3.0], "the `else` branch");
    }

    #[test]
    fn vjp_matches_central_differences_everywhere() {
        let exprs = vec![
            Expr::add(
                Expr::mul(Expr::Param(0), Expr::Param(1)),
                Expr::div(Expr::Param(1), Expr::Param(2)),
            ),
            Expr::sqrt(Expr::add(
                Expr::mul(Expr::Param(0), Expr::Param(0)),
                Expr::Const(1.0),
            )),
            Expr::ln(Expr::add(
                Expr::exp(Expr::Param(0)),
                Expr::mul(Expr::Param(1), Expr::Param(1)),
            )),
            Expr::Sum(vec![
                Expr::mul(Expr::Param(0), Expr::Param(0)),
                Expr::mul(Expr::Param(1), Expr::Const(7.0)),
                Expr::Const(2.0),
            ]),
        ];
        for e in exprs {
            let params = vec![1.7, 2.3, 1.1];
            let g = vjp(&e, &params).unwrap();
            for (i, &gi) in g.iter().enumerate() {
                let fd = central_difference(&e, &params, i, 1e-6).unwrap();
                assert!(
                    within_fast_tolerance(gi, fd),
                    "param {i}: ad {} vs fd {}",
                    gi,
                    fd
                );
            }
        }
    }

    #[test]
    fn a_non_differentiable_graph_is_rejected_before_any_arithmetic() {
        let e = Expr::add(
            Expr::Param(0),
            Expr::Nondiff(crate::expr::NondiffReason::Kink("round".into())),
        );
        let err = vjp(&e, &[1.0]).expect_err("must reject");
        assert_eq!(err.diagnostic().code.code(), "E6004");
    }

    #[test]
    fn domain_errors_are_reported_not_nan() {
        let e = Expr::div(Expr::Param(0), Expr::Const(0.0));
        assert!(matches!(vjp(&e, &[1.0]), Err(EvalError::Domain(_))));
        let e = Expr::ln(Expr::Param(0));
        assert!(matches!(vjp(&e, &[-1.0]), Err(EvalError::Domain(_))));
    }

    #[test]
    fn a_missing_parameter_is_an_error() {
        let e = Expr::add(Expr::Param(0), Expr::Param(3));
        let err = vjp(&e, &[1.0]).expect_err("missing parameter");
        assert!(matches!(
            err,
            EvalError::Diff(DiffError::NoSuchParam { index: 3, .. })
        ));
    }
}
