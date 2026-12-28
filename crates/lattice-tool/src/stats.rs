//! `lat stats` (§13): what a module contains, measured on the Core it lowered to.

use crate::json::{json_object, Json};
use crate::mask::{opcode_mask, OpcodeFamily, OpcodeMask};
use lattice_ast::core::{CoreProgram, Op};
use lattice_expand::check::Expansion;
use std::collections::BTreeMap;

/// The counts the tool reports.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub functions: usize,
    pub regions: usize,
    pub instrs: usize,
    pub obligations: usize,
    pub effects: usize,
    pub caps: usize,
    /// Opcode family → instruction count.
    pub per_family: BTreeMap<String, usize>,
    /// Opcode family name → count of *obligations* it generated.
    pub per_opcode: BTreeMap<String, usize>,
    /// §12.2 derived implementation count per trait, measured after expansion.
    pub derived_impls: BTreeMap<String, usize>,
}

impl Stats {
    pub fn of_program(p: &CoreProgram) -> Stats {
        let mut s = Stats::default();
        for f in &p.functions {
            s.functions += 1;
            s.effects += f.eff.len();
            for r in &f.regions {
                s.regions += 1;
                for ins in &r.instrs {
                    s.instrs += 1;
                    let fam = match OpcodeFamily::from_name(ins.op.family()) {
                        Some(f) => f.name().to_string(),
                        None => ins.op.family().to_string(),
                    };
                    *s.per_family.entry(fam).or_insert(0) += 1;
                    let name = op_name(&ins.op);
                    *s.per_opcode.entry(name).or_insert(0) += 1;
                    if ins.cert.is_some() {
                        s.obligations += 1;
                    }
                }
            }
        }
        s
    }

    /// Program statistics together with source-level derived-impl counts.
    /// Core alone cannot distinguish a hand-written impl from a derived one.
    pub fn of_analysis(p: &CoreProgram, expansion: &Expansion) -> Stats {
        let mut stats = Stats::of_program(p);
        stats.derived_impls = lattice_expand::derive::derived_impl_counts(&expansion.items);
        stats
    }

    pub fn mask(&self, p: &CoreProgram) -> OpcodeMask {
        opcode_mask(p)
    }

    pub fn to_json(&self) -> Json {
        let fams = self
            .per_family
            .iter()
            .map(|(k, v)| (k.clone(), Json::Int(*v as i64)))
            .collect::<Vec<_>>();
        let derived = self
            .derived_impls
            .iter()
            .map(|(k, v)| (k.clone(), Json::Int(*v as i64)))
            .collect::<Vec<_>>();
        json_object(vec![
            ("functions", Json::Int(self.functions as i64)),
            ("regions", Json::Int(self.regions as i64)),
            ("instructions", Json::Int(self.instrs as i64)),
            ("obligations", Json::Int(self.obligations as i64)),
            ("effects", Json::Int(self.effects as i64)),
            ("capabilities", Json::Int(self.caps as i64)),
            (
                "derived_impls",
                Json::Obj(derived.into_iter().collect::<Vec<(String, Json)>>()),
            ),
            (
                "families",
                Json::Obj(fams.into_iter().collect::<Vec<(String, Json)>>()),
            ),
        ])
    }

    /// The human report, one line per family.
    pub fn report(&self) -> String {
        let mut out = format!(
            "functions: {}\nregions: {}\ninstructions: {}\nobligations: {}\neffects: {}\n",
            self.functions, self.regions, self.instrs, self.obligations, self.effects
        );
        if !self.derived_impls.is_empty() {
            let counts = self
                .derived_impls
                .iter()
                .map(|(name, count)| format!("{name}={count}"))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!("derived_impls: {counts}\n"));
        }
        for (fam, n) in &self.per_family {
            out.push_str(&format!("  {fam}: {n}\n"));
        }
        out
    }
}

fn op_name(op: &Op) -> String {
    format!("{:?}", op)
        .split([' ', '{', '('])
        .next()
        .unwrap_or("?")
        .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::core::{
        ArithKind, ArithMode, CoreFn, CoreInstr, CoreRegion, FnKind, PrimTy, Terminator,
    };
    use lattice_ast::Hash;

    fn program(ops: Vec<Op>) -> CoreProgram {
        CoreProgram {
            functions: vec![CoreFn {
                hash: Hash::zero(),
                name: "f".into(),
                params: Vec::new(),
                rets: Vec::new(),
                entry: 0,
                regions: vec![CoreRegion {
                    id: 0,
                    label: "entry".into(),
                    params: Vec::new(),
                    instrs: ops
                        .into_iter()
                        .map(|op| CoreInstr {
                            result: None,
                            op,
                            operands: Vec::new(),
                            lits: Vec::new(),
                            cert: None,
                            trap: false,
                            result_ty: None,
                            signature: None,
                        })
                        .collect(),
                    term: Terminator::Ret(Vec::new(), Vec::new()),
                }],
                kind: FnKind::Sync,
                eff: vec!["sql".into()],
                cost: Vec::new(),
            }],
        }
    }

    #[test]
    fn counts_and_families_are_reported() {
        let p = program(vec![
            Op::Arith {
                kind: ArithKind::Add,
                ty: PrimTy::U32,
                mode: ArithMode::Wrap,
            },
            Op::Arith {
                kind: ArithKind::Mul,
                ty: PrimTy::U32,
                mode: ArithMode::Checked,
            },
            Op::ChanSend,
        ]);
        let s = Stats::of_program(&p);
        assert_eq!(s.functions, 1);
        assert_eq!(s.regions, 1);
        assert_eq!(s.instrs, 3);
        assert_eq!(s.effects, 1);
        assert_eq!(s.per_family.get("arith"), Some(&2));
        assert_eq!(s.per_family.get("concurrency"), Some(&1));
    }

    #[test]
    fn json_is_stable() {
        let p = program(vec![Op::ChanSend]);
        let j = Stats::of_program(&p).to_json().compact();
        assert!(j.starts_with(r#"{"functions":1,"regions":1,"instructions":1,"#));
        assert!(j.contains(r#""concurrency":1"#));
    }

    #[test]
    fn the_report_lists_every_family() {
        let p = program(vec![Op::ChanSend]);
        let report = Stats::of_program(&p).report();
        assert!(report.contains("instructions: 1"));
        assert!(report.contains("concurrency: 1"));
    }
}
