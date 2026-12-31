//! Structural verification of emitted IR (§11.2).
//!
//! `opt -passes=verify` is authoritative, and the driver runs it whenever the
//! toolchain is present. This module is the *local* check that runs
//! unconditionally: it catches the mistakes an emitter makes — an operand used
//! before it is defined, a block without a terminator, a stray brace, a `phi`
//! that names a block which does not define the value it claims — without
//! needing LLVM installed.
//!
//! The check is dominance-aware where it has to be: a `phi` operand must be
//! defined in a block dominating the predecessor it names (or be a parameter),
//! so it is legitimately a forward reference when that block comes later in
//! the text (a loop's back edge, a slice-guard block). Everything else must
//! already be defined.

/// A structural problem in an IR module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrError {
    pub line: usize,
    pub message: String,
}

impl IrError {
    fn new(line: usize, message: impl Into<String>) -> IrError {
        IrError {
            line,
            message: message.into(),
        }
    }
}

fn is_terminator(line: &str) -> bool {
    line.starts_with("ret ")
        || line == "ret void"
        || line.starts_with("br ")
        || line == "unreachable"
        || line.starts_with("switch ")
        || line.starts_with("call void @llvm.trap")
        || line.starts_with("resume ")
}

/// The value a line defines, if any: `%v3 = add …` defines `v3`.
fn defined_value(line: &str) -> Option<String> {
    let eq = line.find(" = ")?;
    let lhs = line[..eq].trim();
    let name = lhs.strip_prefix('%')?;
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

/// The block label a line introduces, if any.
fn block_label(line: &str) -> Option<String> {
    if !line.ends_with(':') || line.contains(char::is_whitespace) || line.starts_with(';') {
        return None;
    }
    Some(line.trim_end_matches(':').to_string())
}

/// Byte offsets of the `%` that introduce a *label* on this line: after the
/// `label` keyword, or as the second element of a `phi` incoming pair.
fn label_positions(line: &str) -> Vec<usize> {
    let mut out = Vec::new();
    for (m, _) in line.match_indices("label") {
        let rest = &line[m + "label".len()..];
        if let Some(off) = rest.find('%') {
            out.push(m + "label".len() + off);
        }
    }
    out
}

/// The `[ value, %label ]` pairs of a `phi`.
fn phi_pairs(line: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut open: Option<usize> = None;
    for (i, c) in line.char_indices() {
        match c {
            '[' => open = Some(i),
            ']' => {
                if let Some(start) = open.take() {
                    let inner = &line[start + 1..i];
                    let (value, label) = match inner.rsplit_once(',') {
                        Some((v, l)) => (v.trim(), l.trim()),
                        None => (inner.trim(), ""),
                    };
                    let name = |s: &str| s.trim_start_matches('%').to_string();
                    let value = match value.rsplit_once(char::is_whitespace) {
                        // `i64 %v3` — the value follows its type.
                        Some((_, v)) => v.trim(),
                        None => value,
                    };
                    out.push((name(value), name(label)));
                }
            }
            _ => {}
        }
    }
    out
}

/// What a function defines, per block.
struct FunctionFacts {
    params: Vec<String>,
    blocks: Vec<String>,
    /// Values defined in each block, in order of appearance.
    defs: std::collections::BTreeMap<String, Vec<String>>,
    /// Successor blocks per block, from `label %…` references on terminators.
    succs: std::collections::BTreeMap<String, Vec<String>>,
    /// Dominator sets for blocks reachable from the entry block.
    dominators: std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
}

/// Collect every function's blocks and definitions: a `phi` may name a block
/// that appears later in the text, so passes must be separated.
fn collect(ir: &str) -> std::collections::BTreeMap<String, FunctionFacts> {
    let mut out: std::collections::BTreeMap<String, FunctionFacts> =
        std::collections::BTreeMap::new();
    let mut current: Option<String> = None;
    let mut block: Option<String> = None;
    for raw in ir.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        if line.starts_with("define ") {
            let name = line
                .find('@')
                .map(|at| line[at + 1..].split('(').next().unwrap_or("").to_string())
                .unwrap_or_default();
            let mut params = Vec::new();
            if let (Some(open), Some(close)) = (line.find('('), line.rfind(')')) {
                for p in line[open + 1..close].split(',') {
                    // Identified LLVM types also start with `%` (`%struct.Pair`);
                    // the parameter value is the last marker on the parameter.
                    if let Some(pct) = p.rfind('%') {
                        params.push(p[pct + 1..].trim().to_string());
                    }
                }
            }
            out.insert(
                name.clone(),
                FunctionFacts {
                    params,
                    blocks: Vec::new(),
                    defs: Default::default(),
                    succs: Default::default(),
                    dominators: Default::default(),
                },
            );
            current = Some(name);
            block = None;
            continue;
        }
        if line.starts_with('}') {
            current = None;
            block = None;
            continue;
        }
        let Some(fname) = current.clone() else {
            continue;
        };
        if let Some(label) = block_label(line) {
            if let Some(f) = out.get_mut(&fname) {
                f.blocks.push(label.clone());
                f.defs.entry(label.clone()).or_default();
            }
            block = Some(label);
            continue;
        }
        if let Some(v) = defined_value(line) {
            let key = block.clone().unwrap_or_default();
            if let Some(f) = out.get_mut(&fname) {
                f.defs.entry(key).or_default().push(v);
            }
        }
        if let Some(from) = &block {
            let mut targets = Vec::new();
            for pos in label_positions(line) {
                let rest = &line[pos + 1..];
                let end = rest
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
                    .unwrap_or(rest.len());
                if end > 0 {
                    targets.push(rest[..end].to_string());
                }
            }
            if !targets.is_empty() {
                if let Some(f) = out.get_mut(&fname) {
                    f.succs.entry(from.clone()).or_default().extend(targets);
                }
            }
        }
    }
    for f in out.values_mut() {
        f.dominators = dominator_sets(f);
    }
    out
}

/// Standard iterative dominators over a function's block graph, entry =
/// first block. Blocks unreachable from the entry are absent from the
/// result; their `phi` operands fall back to the older textual rule.
fn dominator_sets(
    f: &FunctionFacts,
) -> std::collections::BTreeMap<String, std::collections::BTreeSet<String>> {
    let mut dom = std::collections::BTreeMap::new();
    let Some(entry) = f.blocks.first() else {
        return dom;
    };
    let known: std::collections::BTreeSet<&str> = f.blocks.iter().map(|b| b.as_str()).collect();
    let mut reachable: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut work = vec![entry.clone()];
    while let Some(n) = work.pop() {
        if reachable.insert(n.clone()) {
            if let Some(ss) = f.succs.get(&n) {
                for s in ss {
                    if known.contains(s.as_str()) {
                        work.push(s.clone());
                    }
                }
            }
        }
    }
    let mut preds: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();
    for (from, ss) in &f.succs {
        if !reachable.contains(from) {
            continue;
        }
        for s in ss {
            if reachable.contains(s) {
                preds.entry(s.clone()).or_default().push(from.clone());
            }
        }
    }
    for id in &reachable {
        dom.insert(
            id.clone(),
            if id == entry {
                std::collections::BTreeSet::from([entry.clone()])
            } else {
                reachable.clone()
            },
        );
    }
    loop {
        let mut changed = false;
        for id in &reachable {
            if id == entry {
                continue;
            }
            let mut meet: Option<std::collections::BTreeSet<String>> = None;
            if let Some(ps) = preds.get(id) {
                for p in ps {
                    match &meet {
                        None => meet = Some(dom[p].clone()),
                        Some(m) => {
                            meet = Some(m.intersection(&dom[p]).cloned().collect());
                        }
                    }
                }
            }
            if let Some(mut m) = meet {
                m.insert(id.clone());
                if dom[id] != m {
                    dom.insert(id.clone(), m);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    dom
}

/// Check a whole module.
pub fn verify_ir(ir: &str) -> Result<(), Vec<IrError>> {
    let mut errors = Vec::new();
    let facts = collect(ir);
    // LLVM named types live in a separate namespace from SSA values:
    // `%struct.Pair = type { ... }` may be used as `ret %struct.Pair`.
    let named_types: std::collections::BTreeSet<String> = ir
        .lines()
        .filter_map(|line| {
            let (lhs, rhs) = line.trim().split_once(" = type ")?;
            if rhs.is_empty() {
                return None;
            }
            lhs.trim().strip_prefix('%').map(str::to_string)
        })
        .collect();

    let mut current: Option<FunctionFacts> = None;
    let mut current_name = String::new();
    let mut in_function = false;
    let mut depth = 0i32;
    let mut defined: Vec<String> = Vec::new();
    let mut block: Option<String> = None;
    let mut block_has_terminator = true; // the `define` line opens a block
    let mut block_line = 0usize;
    let mut seen_functions: Vec<String> = Vec::new();

    for (i, raw) in ir.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        if line.starts_with("declare ") && in_function {
            errors.push(IrError::new(i + 1, "declaration inside a function"));
            continue;
        }
        if line.starts_with("define ") {
            if in_function {
                errors.push(IrError::new(i + 1, "nested function definition"));
            }
            let name = line
                .find('@')
                .map(|at| line[at + 1..].split('(').next().unwrap_or("").to_string())
                .unwrap_or_default();
            if seen_functions.contains(&name) {
                errors.push(IrError::new(
                    i + 1,
                    format!("duplicate definition of @{name}"),
                ));
            }
            seen_functions.push(name.clone());
            current_name = name.clone();
            current = facts.get(&name).map(|f| FunctionFacts {
                params: f.params.clone(),
                blocks: f.blocks.clone(),
                defs: f.defs.clone(),
                succs: f.succs.clone(),
                dominators: f.dominators.clone(),
            });
            in_function = true;
            depth = 1;
            defined.clear();
            block = None;
            block_has_terminator = true;
            if let Some(f) = &current {
                defined.extend(f.params.iter().cloned());
            }
            // A one-line `define … { ret … }` form.
            if line.ends_with('}') {
                in_function = false;
                depth = 0;
            }
            continue;
        }
        if !in_function {
            continue;
        }
        if line == "}" {
            depth -= 1;
            if !block_has_terminator {
                errors.push(IrError::new(
                    block_line,
                    "block ends without a terminator instruction",
                ));
            }
            if depth == 0 {
                in_function = false;
                current = None;
            }
            continue;
        }
        if let Some(label) = block_label(line) {
            if !block_has_terminator {
                errors.push(IrError::new(
                    block_line,
                    "block ends without a terminator instruction",
                ));
            }
            block_has_terminator = false;
            block_line = i + 1;
            block = Some(label);
            continue;
        }

        // Operands: every `%name` must already be defined — except the value the
        // line defines, labels, and the incoming values of a `phi`, which are
        // defined in the blocks they name.
        let defines = defined_value(line);
        let label_offsets = label_positions(line);
        let is_phi = line.contains(" = phi ");
        let mut checked_phis: Vec<usize> = Vec::new();
        if is_phi {
            for (pos, _) in line.match_indices('[') {
                checked_phis.push(pos);
            }
            for (value, label) in phi_pairs(line) {
                let Some(f) = &current else { continue };
                if !f.blocks.contains(&label) {
                    errors.push(IrError::new(
                        i + 1,
                        format!("phi names undefined block %{label}"),
                    ));
                    continue;
                }
                // The emitter writes `poison` for a region parameter no edge
                // supplies. That is not a value the backend can define, so it is
                // reported here rather than left for the assembler.
                if value == "poison" || value == "undef" {
                    errors.push(IrError::new(
                        i + 1,
                        format!("region parameter %{} has no incoming edge", label),
                    ));
                    continue;
                }
                // A definition in any block dominating the named predecessor
                // is a definition the predecessor can hand over (this subsumes
                // the entry block, whose stack slots and scalar spills the
                // emitter puts there precisely because it dominates every
                // other block — DEVIATIONS D-91). Predecessors unreachable
                // from the entry keep the older textual rule: defined in the
                // predecessor itself or in the entry block.
                let defined_in = |block: &str| -> bool {
                    f.defs
                        .get(block)
                        .map(|d| d.contains(&value))
                        .unwrap_or(false)
                };
                let known = f.params.contains(&value)
                    || match f.dominators.get(&label) {
                        Some(doms) => doms.iter().any(|d| defined_in(d)),
                        None => {
                            defined_in(&label)
                                || f.blocks
                                    .first()
                                    .map(|entry| defined_in(entry))
                                    .unwrap_or(false)
                        }
                    };
                if !known {
                    errors.push(IrError::new(
                        i + 1,
                        format!("phi operand %{value} is not defined in %{label}"),
                    ));
                }
            }
        }
        for (pos, _) in line.match_indices('%') {
            let rest = &line[pos + 1..];
            let end = rest
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
                .unwrap_or(rest.len());
            let name = &rest[..end];
            if name.is_empty() {
                continue;
            }
            if Some(name.to_string()) == defines || named_types.contains(name) {
                continue;
            }
            if label_offsets.contains(&pos) {
                if let Some(f) = &current {
                    if !f.blocks.iter().any(|b| b == name) {
                        errors.push(IrError::new(
                            i + 1,
                            format!("branch to undefined label %{name}"),
                        ));
                    }
                }
                continue;
            }
            if is_phi {
                // Validated pair by pair above.
                continue;
            }
            if !defined.iter().any(|d| d == name) {
                errors.push(IrError::new(
                    i + 1,
                    format!("use of undefined value %{name}"),
                ));
            }
        }
        if let Some(v) = defines {
            defined.push(v);
        }
        if is_terminator(line) {
            block_has_terminator = true;
            let _ = &block;
        }
    }
    let _ = current_name;
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_well_formed_module_passes() {
        let ir = "\
; comment
define i64 @lat_f(i64 %v0) {
R0:
  %v1 = add i64 %v0, 1
  ret i64 %v1
}

declare i64 @lat_rt_call(i64)
";
        assert_eq!(verify_ir(ir), Ok(()));
    }

    #[test]
    fn a_declaration_inside_a_function_is_invalid() {
        let ir = "define double @f(double %v0) {\nR0:\n  declare double @llvm.sqrt.f64(double)\n  ret double %v0\n}";
        let errors = verify_ir(ir).expect_err("declarations must be global");
        assert!(errors
            .iter()
            .any(|e| e.message.contains("declaration inside")));
    }

    #[test]
    fn a_use_before_definition_fails() {
        let ir = "\
define i64 @lat_f(i64 %v0) {
R0:
  %v1 = add i64 %v0, %v2
  ret i64 %v1
}
";
        let errs = verify_ir(ir).expect_err("must reject");
        assert!(errs[0].message.contains("%v2"), "{errs:?}");
    }

    #[test]
    fn a_missing_terminator_fails() {
        let ir = "\
define i64 @lat_f(i64 %v0) {
R0:
  %v1 = add i64 %v0, 1
}
";
        let errs = verify_ir(ir).expect_err("must reject");
        assert!(errs[0].message.contains("terminator"), "{errs:?}");
    }

    #[test]
    fn a_branch_label_is_not_a_value_use() {
        let ir = "\
define i64 @lat_f(i64 %v0) {
R1:
  %v1 = icmp sgt i64 %v0, 0
  br i1 %v1, label %R2, label %R3
R2:
  ret i64 1
R3:
  ret i64 0
}
";
        assert_eq!(verify_ir(ir), Ok(()));
    }

    #[test]
    fn a_phi_may_forward_reference_its_predecessor() {
        // The back edge names a block that appears later: legal SSA, and the
        // shape every loop has.
        let ir = "\
define i64 @lat_f(i64 %v0) {
R1:
  br label %R2
R2:
  %v1 = phi i64 [ %v0, %R1 ], [ %v4, %R3 ]
  %v2 = icmp slt i64 %v1, 10
  br i1 %v2, label %R3, label %R4
R3:
  %v4 = add i64 %v1, 1
  br label %R2
R4:
  ret i64 %v1
}
";
        assert_eq!(verify_ir(ir), Ok(()));
    }

    #[test]
    fn a_phi_naming_its_own_block_is_rejected() {
        let ir = "\
define i64 @lat_f(i64 %v0) {
R1:
  br label %R2
R2:
  %v1 = phi i64 [ 0, %R2 ]
  ret i64 %v1
}
";
        let errs = verify_ir(ir).expect_err("must reject");
        assert!(
            errs[0].message.contains("phi operand") || errs[0].message.contains("phi names"),
            "{errs:?}"
        );
    }
}
