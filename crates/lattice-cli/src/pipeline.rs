//! The compiler pipeline the commands share: read → parse → expand → lower →
//! solve obligations → order.
//!
//! Every command goes through the *same* function, so `lat stats` can never
//! report on a program `lat check` would reject: there is one program.

use lattice_ast::core::CoreProgram;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use lattice_expand::check::{expand_module, ExpandConfig, Expansion};
use lattice_expand::gates::CrateShape;
use lattice_expand::lower::{ObligationKind, ObligationRequest};
use lattice_solver::counterexample::Reject;
use lattice_solver::tactics::{solve, Obligation, SolveOutcome, Tactic};

/// What one source file became.
pub struct Analyzed {
    pub path: String,
    pub src: String,
    pub diagnostics: Vec<Diagnostic>,
    pub core: CoreProgram,
    /// Present only when the file parsed and expanded.
    pub expansion: Option<Expansion>,
}

impl Analyzed {
    pub fn failed(&self) -> bool {
        !self.diagnostics.is_empty()
    }
    /// Names of functions in source order, which `run` and `test` need.
    pub fn function_names(&self) -> Vec<String> {
        self.core.functions.iter().map(|f| f.name.clone()).collect()
    }

    /// Erasure options carrying the module's aggregate layout. Without it,
    /// struct parameters and fields are dropped from LIR (D-49).
    pub fn erase_options(&self) -> lattice_lir::erase::EraseOptions {
        let items = self
            .expansion
            .as_ref()
            .map(|ex| ex.items.as_slice())
            .unwrap_or(&[]);
        lattice_lir::erase::EraseOptions::new(lattice_lir::layout::LayoutEnv::from_items(items))
    }
}

/// Analysis options that map onto declared policy rather than convenience.
#[derive(Clone, Debug)]
pub struct Options {
    /// Run the §8 policy gates (quality findings are diagnostics too).
    pub policy: bool,
    /// Run the `clang` header preflight (§7).
    pub preflight: bool,
    /// Crate shape from the manifest (`[package] kind`, `[arch] role`,
    /// `[quality] profile`) — §1.2/§8. Resolved once by `settings`.
    pub shape: CrateShape,
    /// `[solver] budget_steps`: solver iterations per obligation (§6.3).
    pub budget_steps: u64,
    /// `--triple T`, already parsed: the target whose facts `#[cfg]` evaluates
    /// against (§3.2). `None` means the host facts (`linux`/`x86_64`). The CLI
    /// rejects a malformed triple as a usage error, so nothing here needs to.
    pub facts: Option<lattice_expand::cfg::TargetFacts>,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            policy: true,
            preflight: false,
            shape: CrateShape::default(),
            budget_steps: 20_000,
            facts: None,
        }
    }
}

/// Analyze `src` as if it lived at `path`.
pub fn analyze(path: &str, src: &str, opts: &Options) -> Analyzed {
    let file = lattice_expand::parse_file(src);
    if !file.diagnostics.is_empty() {
        let mut diagnostics = file.diagnostics.clone();
        order(&mut diagnostics);
        return Analyzed {
            path: path.into(),
            src: src.into(),
            diagnostics,
            core: CoreProgram {
                functions: Vec::new(),
            },
            expansion: None,
        };
    }
    let facts = opts
        .facts
        .clone()
        .unwrap_or_else(lattice_expand::cfg::TargetFacts::linux_x86_64);
    let ex = expand_module(
        &file.items,
        &ExpandConfig {
            policy: opts.policy,
            preflight: opts.preflight,
            shape: opts.shape.clone(),
            facts,
            ..ExpandConfig::default()
        },
    );
    let mut diagnostics = ex.diagnostics.clone();
    diagnostics.extend(ex.policy.iter().cloned());
    // Obligations are solved by the same solver the compiler uses; a rejection
    // becomes an E4002/E4003/E4004-family diagnostic carrying its CE (§15).
    for req in &ex.lowered.reqs {
        let mut ob = Obligation::new(req.goal.clone(), tactic_for(req.kind));
        ob.budget_steps = opts.budget_steps;
        if let SolveOutcome::Rejected(r) = solve(&ob) {
            diagnostics.push(reject_diagnostic(req, r));
        }
    }
    order(&mut diagnostics);
    let core = CoreProgram {
        functions: ex.lowered.funcs.clone(),
    };
    Analyzed {
        path: path.into(),
        src: src.into(),
        diagnostics,
        core,
        expansion: Some(ex),
    }
}

/// Read and analyze a file.
pub fn analyze_file(path: &str, opts: &Options) -> std::io::Result<Analyzed> {
    let src = std::fs::read_to_string(path)?;
    Ok(analyze(path, &src, opts))
}

fn tactic_for(kind: ObligationKind) -> Tactic {
    match kind {
        ObligationKind::Index => Tactic::Arr,
        // A shift's obligation is `amount < bit width`: a linear inequality over
        // the shift amount. Sending it to the bit-vector tactic rejected every
        // shift — including `a << 3` — as "outside the generated fragment".
        _ => Tactic::Lia,
    }
}

fn reject_diagnostic(req: &ObligationRequest, r: Reject) -> Diagnostic {
    let mut d = Diagnostic::new(error_code(r.code), req.span, r.message).with_subcode(r.sub);
    d.goal = Some(req.goal.statement.clone());
    d.counterexample = r.counterexample.map(|c| c.ce_field());
    d.residual = r.residual;
    d
}

/// Turn a solver's `&'static str` code into the enum, defaulting to `E4002`
/// because a rejection with an unknown label is still a failed proof.
fn error_code(code: &str) -> ErrorCode {
    use ErrorCode::*;
    match code {
        "E1001" => Lex,
        "E1002" => Parse,
        "E1003" => Macro,
        "E1004" => Name,
        "E1005" => Cfg,
        "E2001" => Type,
        "E2002" => NotCopy,
        "E2003" => NotPodCabi,
        "E2004" => Exhaustive,
        "E2005" => NotSend,
        "E2006" => NotSync,
        "E2007" => MutBorrow,
        "E3001" => DoubleConsume,
        "E3002" => Borrow,
        "E3003" => Leak,
        "E3004" => SecretLeak,
        "E3005" => Capability,
        "E3006" => LockOrder,
        "E3007" => Concurrency,
        "E3009" => Cleanup,
        "E4001" => Contract,
        "E4003" => Assert,
        "E4004" => Bounds,
        "E4005" => Termination,
        "E4006" => Separation,
        "E4007" => Cost,
        "E5001" => RawEscape,
        "E5002" => FfiBoundary,
        "E5003" => HeaderMismatch,
        "E5004" => Shim,
        "E5005" => Backend,
        "E6001" => ChorLocality,
        "E6002" => ChorKoc,
        "E6003" => ChorShape,
        "E6004" => DiffTarget,
        "E7001" => DeadDecl,
        "E7002" => UselessValue,
        "E7003" => Hollow,
        "E7004" => VacuousWrapper,
        "E7005" => ExternInApp,
        "E7006" => Clone,
        "E7007" => SchemaCoupling,
        "E7008" => LossyError,
        "E7009" => PrimitiveObsession,
        "E7010" => UnreachableArm,
        "E7012" => Disconnected,
        "E8001" => Bundle,
        "E8002" => RuntimeCap,
        "E8003" => LatrTooOld,
        _ => Proof,
    }
}

/// Sort into §15.1.1 precedence: `E1 → E5(bind) → E2 → E3 → E4 → E6 → E7 →
/// E5(backend) → E8`, numeric inside a class, then position.
///
/// `ErrorCode::precedence` already encodes the class order; E5 is split here
/// because a header mismatch (`E5003`) is a bind-preflight finding while a
/// missing toolchain (`E5005`) is a backend one, and the spec orders them apart.
pub fn order(diags: &mut [Diagnostic]) {
    diags.sort_by(|a, b| {
        let ka = class(a.code);
        let kb = class(b.code);
        ka.cmp(&kb)
            .then(a.code.code().cmp(b.code.code()))
            .then(a.span.start.cmp(&b.span.start))
            .then(a.message.cmp(&b.message))
    });
}

fn class(code: ErrorCode) -> u8 {
    match code.code() {
        c if c.starts_with("E1") => 0,
        "E5005" | "E5004" => 7,
        c if c.starts_with("E5") => 1,
        c if c.starts_with("E2") => 2,
        c if c.starts_with("E3") => 3,
        c if c.starts_with("E4") => 4,
        c if c.starts_with("E6") => 5,
        c if c.starts_with("E7") => 6,
        _ => 8,
    }
}

/// A diagnostic whose span is a source position, for tool-level failures.
pub fn tool_diagnostic(code: ErrorCode, sub: &'static str, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, Span::dummy(), msg).with_subcode(sub)
}

/// Names of `#[test]` functions in source order (attributes are visible on the
/// expanded items, which is also what `lat test` runs).
pub fn test_names(a: &Analyzed) -> Vec<String> {
    let Some(ex) = &a.expansion else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in &ex.items {
        if let lattice_ast::surface::ItemKind::Fn(f) = &item.kind {
            let is_test = item.attrs.iter().any(|attr| attr.name() == "test");
            if is_test {
                out.push(f.name.name.clone());
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const OK: &str =
        "pub fn add(a: u64, b: u64) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { a + b }\n";

    #[test]
    fn a_clean_program_has_no_diagnostics_and_one_core_function() {
        let a = analyze("t.lat", OK, &Options::default());
        assert!(a.diagnostics.is_empty(), "{:?}", messages(&a));
        assert_eq!(a.function_names(), vec!["add"]);
    }

    #[test]
    fn a_parse_error_stops_before_lowering() {
        let a = analyze("t.lat", "fn f( {", &Options::default());
        assert!(a.failed());
        assert!(a.expansion.is_none());
        assert_eq!(a.diagnostics[0].code, ErrorCode::Parse);
    }

    #[test]
    fn diagnostics_are_ordered_by_precedence_then_position() {
        let mut d = vec![
            Diagnostic::new(ErrorCode::Proof, Span::new(5, 6), "b"),
            Diagnostic::new(ErrorCode::Backend, Span::new(1, 2), "c"),
            Diagnostic::new(ErrorCode::Type, Span::new(9, 10), "a"),
            Diagnostic::new(ErrorCode::Type, Span::new(3, 4), "a"),
        ];
        order(&mut d);
        let codes: Vec<_> = d.iter().map(|x| x.code.code()).collect();
        assert_eq!(codes, vec!["E2001", "E2001", "E4002", "E5005"]);
        assert_eq!(d[0].span.start, 3);
    }

    #[test]
    fn test_attributes_are_discovered() {
        let src = "#[test]\nfn t_one() eff() cost(time <= 2, work <= 2, mem = 0) { }\n";
        let a = analyze("t.lat", src, &Options::default());
        assert_eq!(test_names(&a), vec!["t_one"]);
    }

    fn messages(a: &Analyzed) -> Vec<String> {
        a.diagnostics
            .iter()
            .map(|d| format!("{} {}", d.code.code(), d.message))
            .collect()
    }
}
