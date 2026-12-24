//! A small, hand-rolled argument parser.
//!
//! The CLI contract (§15.2) is a fixed set of subcommands and flags; a parser
//! generator would add a dependency and a second source of truth for the help
//! text. Unknown flags are an error, never silently ignored: a typo must not
//! turn into a default.

/// One parsed command line.
#[derive(Clone, Debug, Default)]
pub struct Args {
    pub command: String,
    /// Positional operands, in order.
    pub positional: Vec<String>,
    /// `--flag` and `--flag=value` pairs, in order.
    flags: Vec<(String, Option<String>)>,
}

/// Which flags take a value. Everything else is boolean.
const VALUE_FLAGS: &[&str] = &[
    "target",
    "triple",
    "emit-header",
    "fp-mode",
    "entry",
    "caps",
    "suite",
    "trusted-pubkey",
    "sign-key",
    "o",
    "mask",
    "std-dir",
    "runtime-dir",
    "arg",
    "root",
];

/// Boolean flags the commands accept together, for validation.
const BOOL_FLAGS: &[&str] = &[
    "json",
    "first",
    "ssmf",
    "human",
    "skel",
    "stats",
    "check",
    "write",
    "deterministic",
    "freestanding",
    "surface",
    "all",
    "quiet",
    "help",
];

impl Args {
    pub fn parse(argv: &[String]) -> Result<Args, String> {
        let mut args = Args::default();
        let mut i = 0;
        // The first non-flag token names the command.
        if let Some(first) = argv.first() {
            if !first.starts_with('-') {
                args.command = first.clone();
                i = 1;
            }
        }
        while i < argv.len() {
            let tok = &argv[i];
            if let Some(body) = tok.strip_prefix("--").or_else(|| tok.strip_prefix('-')) {
                let (name, inline) = match body.split_once('=') {
                    Some((n, v)) => (n.to_string(), Some(v.to_string())),
                    None => (body.to_string(), None),
                };
                if VALUE_FLAGS.contains(&name.as_str()) {
                    let value = match inline {
                        Some(v) => v,
                        None => {
                            i += 1;
                            match argv.get(i) {
                                Some(v) => v.clone(),
                                None => return Err(format!("`--{name}` needs a value")),
                            }
                        }
                    };
                    args.flags.push((name, Some(value)));
                } else if BOOL_FLAGS.contains(&name.as_str()) {
                    if inline.is_some() {
                        return Err(format!("`--{name}` takes no value"));
                    }
                    args.flags.push((name, None));
                } else {
                    return Err(format!("unknown flag `--{name}`"));
                }
            } else {
                args.positional.push(tok.clone());
            }
            i += 1;
        }
        Ok(args)
    }

    pub fn flag(&self, name: &str) -> bool {
        self.flags.iter().any(|(n, _)| n == name)
    }

    pub fn value(&self, name: &str) -> Option<&str> {
        self.flags
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .and_then(|(_, v)| v.as_deref())
    }

    /// Flags each command actually reads (§15.2). A flag that a command would
    /// ignore is a usage error: an accepted-but-ignored `--json` on `run` is the
    /// kind of quiet no-op that makes a CLI untrustworthy.
    pub fn validate(&self) -> Result<(), String> {
        // One entry per command, listing exactly the flags that command reads.
        // A flag the code would ignore is a usage error: `--emit-header`,
        // `--sign-key`, `--trusted-pubkey`, `--std-dir`, `--runtime-dir` and
        // `--json` on `run` are §15.2 items the CLI does not implement, and
        // silently accepting them would make "the command exists" look like
        // conformance. See `STATUS.md` §15.2 for the inventory.
        let allowed: &[&str] = match self.command.as_str() {
            "check" => &["json", "first"],
            "build" => &["target", "triple", "fp-mode", "freestanding", "o", "quiet"],
            "run" => &["entry", "caps", "arg", "deterministic"],
            "test" => &["suite"],
            "view" => &["ssmf", "human", "skel"],
            "stats" => &["json", "first"],
            "mask" => &["stats", "json", "first"],
            "doc" => &["o", "json", "first"],
            "format" => &["check", "write", "json"],
            "audit-repo" => &["root", "json"],
            "help" | "version" => &[],
            _ => return Ok(()),
        };
        for (name, _) in &self.flags {
            if !allowed.contains(&name.as_str()) {
                return Err(usage_error(&format!(
                    "`{}` has no flag `--{name}`",
                    self.command
                )));
            }
        }
        Ok(())
    }

    pub fn values(&self, name: &str) -> Vec<String> {
        self.flags
            .iter()
            .filter(|(n, _)| n == name)
            .filter_map(|(_, v)| v.clone())
            .collect()
    }
}

/// The `lat` help screen. Subcommands are grouped the way §15.2 groups them:
/// checking, running, and the tooling contract of §13.
pub const HELP: &str = "\
lat — the LATTICE reference toolchain (SPEC §15.2)

USAGE
  lat check <file.lat|lat.toml> [--json] [--first] [--triple T]
  lat build <file.lat|lat.toml> --target <llvm|llvm-ir|c-lib|c-shared> -o <out>
                     [--fp-mode strict|fast] [--triple T] [--freestanding]
  lat run   <file.lat|lat.toml> [--entry NAME] [--caps csv] [--deterministic]
                     [--arg VALUE]...
  lat test  <file.lat|lat.toml> [--suite <1..32|all>]
  lat view  <file.lat> [--ssmf|--human|--skel]
  lat stats <file.lat> [--json] [--first]
  lat mask  <file.lat|surface> [--stats|--json] [--first]
  lat doc   <file.lat> [-o <dir>] [--json]
  lat format <file.lat> [--check] [--surface] [--write]
  lat audit-repo [--root <dir>] [--json]

NOTES
  * The manifest (`lat.toml`, §1.2) is found by walking up from the argument —
    a program or the manifest itself. Without one, the *chosen* defaults apply
    (profile `strict`, executor `multi`, deterministic `false`, solver budget
    20 000 steps, `allowed = [stdio, env, clock]`): §1.2 does not norm them, so
    they are this implementation's choice, filed as errata E-04 (DEVIATIONS.md). `[quality] profile`, `[solver] budget_steps`, `[runtime]` and
    `[capabilities] allowed` are read by every command; the profile has no CLI
    override and no off value.
  * `run --caps` may narrow `[capabilities] allowed`, never exceed it (E8002).
  * There are no relaxation flags (§15.2): the profile is manifest-declared.
  * `check --json` emits the §13 diagnostic array in §15.1.1 precedence order.
  * A flag the command does not read is a usage error, not a quiet no-op:
    `run` has no `--json` (§15.2 lists none), and `--emit-header`, `--sign-key`
    and `--trusted-pubkey` are not implemented at all.
  * A rejection is one CEGSS line: `◄ ⚠ REJECT <file>:<line> [CODE]: goal | CE: ce`.
  * `lat audit-repo` measures the §6.1/§12.6 budgets, the absence of `unsafe`
    and of external dependencies, and the presence of the §14 corpus.
  * `lat test --suite N` runs the `#[test]` functions whose stable position
    modulo 32 is `N-1`; `all` (the default) runs every one of them.
";

/// Usage errors all look the same and exit 2, so a script can tell a mistyped
/// command from a rejected program.
pub fn usage_error(msg: &str) -> String {
    format!("lat: {msg}\n\n{HELP}")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn argv(s: &str) -> Vec<String> {
        s.split_whitespace().map(|x| x.to_string()).collect()
    }

    #[test]
    fn a_command_and_its_flags_parse() {
        let a = Args::parse(&argv("check f.lat --json --first")).unwrap();
        assert_eq!(a.command, "check");
        assert_eq!(a.positional, vec!["f.lat"]);
        assert!(a.flag("json") && a.flag("first"));
    }

    #[test]
    fn value_flags_take_the_next_token_or_an_equals_form() {
        let a = Args::parse(&argv("build f.lat --target llvm-ir -o out.ll")).unwrap();
        assert_eq!(a.value("target"), Some("llvm-ir"));
        assert_eq!(a.value("o"), Some("out.ll"));
        let b = Args::parse(&argv("build f.lat --target=llvm-ir")).unwrap();
        assert_eq!(b.value("target"), Some("llvm-ir"));
    }

    #[test]
    fn repeated_flags_are_kept_in_order() {
        let a = Args::parse(&argv("run f.lat --arg 1 --arg 2")).unwrap();
        assert_eq!(a.values("arg"), vec!["1", "2"]);
    }

    #[test]
    fn an_unknown_flag_is_an_error_not_a_default() {
        let e = Args::parse(&argv("check f.lat --lenient")).unwrap_err();
        assert!(e.contains("unknown flag"), "{e}");
    }

    #[test]
    fn a_missing_value_is_an_error() {
        let e = Args::parse(&argv("build f.lat --target")).unwrap_err();
        assert!(e.contains("needs a value"), "{e}");
    }

    #[test]
    fn a_flag_the_command_does_not_read_is_a_usage_error() {
        // §15.2 lists these, but the code reads none of them. Accepting one and
        // ignoring it would make "the command exists" look like conformance.
        for line in [
            "run f.lat --json",
            "check f.lat --triple x86_64-unknown-linux-gnu",
            "format f.lat --surface",
            "build f.lat --target llvm-ir -o o.ll --emit-header h.h",
            "audit-repo --std-dir std/",
        ] {
            let a = Args::parse(&argv(line)).unwrap();
            let err = a.validate().expect_err(line);
            assert!(err.contains("has no flag"), "{line}: {err}");
        }
        // Values the command does read stay accepted.
        assert!(
            Args::parse(&argv("build f.lat --target llvm-ir -o o.ll --triple t"))
                .unwrap()
                .validate()
                .is_ok()
        );
        assert!(Args::parse(&argv("format f.lat --check"))
            .unwrap()
            .validate()
            .is_ok());
        assert!(Args::parse(&argv("run f.lat --entry main --caps sql"))
            .unwrap()
            .validate()
            .is_ok());
    }
}
