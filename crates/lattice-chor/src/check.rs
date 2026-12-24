//! Running the laws in the spec's diagnostic order (§9, §15.1.1).

use crate::ast::ChorFn;
use crate::epp::{project_all, LocalFn};
use lattice_ast::diag::Diagnostic;

/// The verdict for one choreography.
#[derive(Clone, Debug)]
pub struct ChorVerdict {
    pub diagnostics: Vec<Diagnostic>,
    /// The projections, produced only when every law holds.
    pub projections: Vec<LocalFn>,
}

impl ChorVerdict {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
    /// `E6001` before `E6002` before `E6003`, as §9 requires.
    pub fn codes(&self) -> Vec<&'static str> {
        self.diagnostics.iter().map(|d| d.code.code()).collect()
    }
}

/// Check the laws and, if they hold, project.
pub fn check_chor(f: &ChorFn) -> ChorVerdict {
    let mut diagnostics = Vec::new();
    diagnostics.extend(crate::locality::check(f));
    if diagnostics.is_empty() {
        diagnostics.extend(crate::koc::check(f));
    }
    if diagnostics.is_empty() {
        diagnostics.extend(crate::escrow::check(f));
    }
    if !diagnostics.is_empty() {
        return ChorVerdict {
            diagnostics,
            projections: Vec::new(),
        };
    }
    match project_all(f) {
        Ok(p) => ChorVerdict {
            diagnostics,
            projections: p,
        },
        Err(d) => ChorVerdict {
            diagnostics: vec![d],
            projections: Vec::new(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{ChorExpr, ChorStmt, Located};

    fn good() -> ChorFn {
        ChorFn {
            name: "stock".into(),
            nodes: vec!["client".into(), "server".into()],
            params: vec![("req".into(), Located::new("client", true))],
            rets: vec![("client".into(), true), ("server".into(), true)],
            body: vec![
                ChorStmt::Send {
                    value: ChorExpr::Var("req".into()),
                    src: "client".into(),
                    dst: "server".into(),
                    linear: true,
                },
                ChorStmt::SendTag {
                    tag: "Done".into(),
                    src: "server".into(),
                    dst: "client".into(),
                },
            ],
        }
    }

    #[test]
    fn a_well_formed_choreography_projects() {
        let v = check_chor(&good());
        assert!(v.is_ok(), "{:?}", v.diagnostics);
        assert_eq!(v.projections.len(), 2);
        assert_eq!(v.projections[1].ops.len(), 2);
    }

    #[test]
    fn locality_is_reported_before_koc() {
        let mut f = good();
        f.body.insert(
            0,
            ChorStmt::Call {
                node: "server".into(),
                target: "peek".into(),
                args: vec![ChorExpr::Var("req".into())],
                result: None,
                linear: false,
            },
        );
        f.body.push(ChorStmt::Match {
            scrutinee: ChorExpr::Var("req".into()),
            arms: vec![crate::ast::Arm {
                tag: "X".into(),
                body: vec![ChorStmt::Call {
                    node: "server".into(),
                    target: "t".into(),
                    args: vec![],
                    result: None,
                    linear: false,
                }],
            }],
        });
        let v = check_chor(&f);
        assert!(!v.is_ok());
        assert_eq!(v.codes()[0], "E6001", "locality comes first");
        assert!(v.projections.is_empty());
    }

    #[test]
    fn a_law_violation_produces_no_projections() {
        let mut f = good();
        f.body.push(ChorStmt::Send {
            value: ChorExpr::Var("req".into()),
            src: "server".into(),
            dst: "client".into(),
            linear: true,
        });
        let v = check_chor(&f);
        assert!(!v.is_ok());
        assert!(
            v.projections.is_empty(),
            "no projection from a broken choreography"
        );
    }
}
