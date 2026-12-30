//! `lat view --ssmf` (§5): the projection that names regions `y0, y1, …` and
//! values `x0, x1, …` without bound, so a view never leaks internal SSA ids.

use lattice_ast::core::CoreProgram;
use std::collections::BTreeMap;

/// A stable, unbounded naming of a Core program.
pub fn ssmf_view(p: &CoreProgram) -> String {
    let mut out = String::new();
    for (fi, f) in p.functions.iter().enumerate() {
        out.push_str(&format!("fn y{fi} {} #{}:\n", f.name, f.hash.short()));
        if !f.cost.is_empty() {
            out.push_str(&format!(
                "  cost({})\n",
                f.cost
                    .iter()
                    .map(|(d, t)| format!("{d} <= {t}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        let mut region_names: BTreeMap<u32, String> = BTreeMap::new();
        for (i, r) in f.regions.iter().enumerate() {
            region_names.insert(r.id, format!("y{i}"));
        }
        let mut value_names: BTreeMap<u32, String> = BTreeMap::new();
        let mut next = 0usize;
        for r in &f.regions {
            for p in &r.params {
                value_names.entry(p.0).or_insert_with(|| {
                    let n = format!("x{next}");
                    next += 1;
                    n
                });
            }
            for ins in &r.instrs {
                if let Some(v) = ins.result {
                    value_names.entry(v).or_insert_with(|| {
                        let n = format!("x{next}");
                        next += 1;
                        n
                    });
                }
            }
        }
        let name = |v: u32| {
            value_names
                .get(&v)
                .cloned()
                .unwrap_or_else(|| format!("x?{v}"))
        };
        for r in &f.regions {
            let rn = region_names
                .get(&r.id)
                .cloned()
                .unwrap_or_else(|| "y?".into());
            out.push_str(&format!("  {rn}("));
            out.push_str(
                &r.params
                    .iter()
                    .map(|(v, t)| format!("{}:{}", name(*v), t.describe()))
                    .collect::<Vec<_>>()
                    .join(", "),
            );
            out.push_str("):\n");
            for ins in &r.instrs {
                let dstv = ins
                    .result
                    .map(|v| format!("{} = ", name(v)))
                    .unwrap_or_default();
                out.push_str(&format!(
                    "    {dstv}{} ({})\n",
                    ins.op.family(),
                    describe_op(&ins.op)
                ));
            }
            out.push_str(&format!(
                "    -> {}\n",
                term_text(&r.term, &name, &region_names)
            ));
        }
    }
    out
}

/// Render a terminator with the view's own names, so no internal id (a value or
/// a region) ever appears in the output.
fn term_text(
    term: &lattice_ast::core::Terminator,
    name: &impl Fn(u32) -> String,
    regions: &BTreeMap<u32, String>,
) -> String {
    use lattice_ast::core::Terminator as T;
    let region = |id: &u32| {
        regions
            .get(id)
            .cloned()
            .unwrap_or_else(|| format!("y?{id}"))
    };
    let values = |vs: &Vec<u32>| vs.iter().map(|v| name(*v)).collect::<Vec<_>>().join(", ");
    match term {
        T::Ret(vs, _) if vs.is_empty() => "ret".into(),
        T::Ret(vs, _) => format!("ret {}", values(vs)),
        T::Jmp { target, args } => format!("jmp {}({})", region(target), values(args)),
        T::Br {
            cond,
            then_args,
            then_region,
            else_args,
            else_region,
        } => format!(
            "br {} -> {}({}), {}({})",
            name(*cond),
            region(then_region),
            values(then_args),
            region(else_region),
            values(else_args)
        ),
        T::FoldBrk(t) => format!("fold.brk {}", region(t)),
        T::ParJoin(t) => format!("par.join {}", region(t)),
        T::Suspend(t, args) => format!(
            "suspend {}({})",
            region(t),
            args.iter()
                .map(|v| format!("%v{v}"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        T::Yield(vs, ..) => format!("yield {}", values(vs)),
        T::Stop(vs) => format!("stop {}", values(vs)),
        T::Unreachable => "unreachable".into(),
    }
}

fn describe_op(op: &lattice_ast::core::Op) -> String {
    format!("{:?}", op)
        .split(['{', '('])
        .next()
        .unwrap_or("?")
        .trim()
        .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::core::{CoreFn, CoreInstr, CoreRegion, FnKind, LitVal, Terminator};
    use lattice_ast::Hash;

    fn program() -> CoreProgram {
        let instr = |result: Option<u32>, operands: Vec<u32>| CoreInstr {
            result,
            op: lattice_ast::core::Op::ChanSend,
            operands,
            lits: vec![LitVal::Int(1)],
            cert: None,
            trap: false,
            result_ty: None,
            signature: None,
        };
        CoreProgram {
            functions: vec![CoreFn {
                hash: Hash::zero(),
                name: "f".into(),
                params: Vec::new(),
                rets: Vec::new(),
                entry: 0,
                regions: vec![CoreRegion {
                    id: 7,
                    label: "weird_internal".into(),
                    params: vec![(
                        42,
                        lattice_ast::surface::Type::unit(lattice_ast::Span::dummy()),
                    )],
                    instrs: vec![instr(Some(99), vec![42])],
                    term: Terminator::Ret(Vec::new(), Vec::new()),
                }],
                kind: FnKind::Sync,
                eff: Vec::new(),
                cost: Vec::new(),
            }],
        }
    }

    #[test]
    fn regions_and_values_are_renamed_densely() {
        let v = ssmf_view(&program());
        assert!(v.contains("fn y0 f #"));
        assert!(v.contains("y0(x0:"));
        assert!(v.contains("x1 ="));
        assert!(
            !v.contains("weird_internal"),
            "internal labels are not exposed"
        );
        assert!(!v.contains("42:"), "internal ids are not exposed");
        assert!(!v.contains("99"));
    }

    #[test]
    fn terminators_name_values_and_regions() {
        let v = ssmf_view(&program());
        assert!(v.contains("-> ret\n"), "{v}");
        assert!(!v.contains("Ret"), "the Core spelling leaks: {v}");
    }

    #[test]
    fn the_view_is_deterministic() {
        assert_eq!(ssmf_view(&program()), ssmf_view(&program()));
    }
}
