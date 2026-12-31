//! Argument parsing and the single §15.2 / §13 CLI inventory.
//!
//! `COMMANDS` is the single source of truth for `lat --help`, `lat --help --json`,
//! `validate()`, and the conformance test `tests/cli_inventory.rs`. A flag that
//! a command does not read is a usage error: a typo must never turn into a
//! default, and "the command exists" must not pretend to be conformance.

use crate::error::{usage_error, CliError};
use lattice_tool::json::{json_array, json_object, Json};

/// One parsed command line.
#[derive(Clone, Debug, Default)]
pub struct Args {
    pub command: String,
    /// Positional operands, in order. For `mod`, the first is the subcommand.
    pub positional: Vec<String>,
    /// `--flag` and `--flag=value` pairs, in order.
    flags: Vec<(String, Option<String>)>,
}

/// Which flags take a value. Everything else is boolean.
const VALUE_FLAGS: &[&str] = &[
    "target",
    "backend",
    "triple",
    "emit-header",
    "fp-mode",
    "entry",
    "caps",
    "suite",
    "trusted-pubkey",
    "o",
    "mask",
    "std-dir",
    "runtime-dir",
    "arg",
    "trace",
    "root",
    "mod",
    "domain",
    "regression",
    "module",
    "format",
    "version",
    "op-matrix",
];

/// Flags that existed once and no longer do: `(command, flag, where the setting
/// went)`.
///
/// A removed flag must explain itself (§15.2's surface is a contract): "unknown
/// flag" alone would leave the author of a working build script guessing why a
/// command that accepted `--fp-mode` yesterday now rejects it (D-84).
const RETIRED_FLAGS: &[(&str, &str, &str)] = &[(
    "build",
    "fp-mode",
    "the FP contract is manifest-declared: put `fp = \"strict\"` (default) or `fp = \"fast\"` in [quality] of lat.toml (§10, §11.3)",
)];

/// Boolean flags known to the parser.
const BOOL_FLAGS: &[&str] = &[
    "json",
    "first",
    "ssmf",
    "core",
    "human",
    "skel",
    "lir",
    "stats",
    "check",
    "write",
    "derived",
    "contracts",
    "types",
    "sizes",
    "deterministic",
    "freestanding",
    "surface",
    "all",
    "quiet",
    "help",
    "lib",
    "bin",
    "offline",
    "allow-retracted",
    "online",
    "require-sources",
];

/// The five categories partition the 16 commands of §15.2.
pub const CATEGORIES: &[&str] = &[
    "Project & build",
    "Package",
    "Run & test",
    "Tooling & IDE",
    "Audit",
];

/// One row of the §15.2 command inventory.
#[derive(Clone, Copy, Debug)]
pub struct CommandSpec {
    pub name: &'static str,
    pub category: &'static str,
    pub summary: &'static str,
    pub flags: &'static [&'static str],
}

/// The 16 normative commands and exactly their §15.2 flags.
pub const COMMANDS: &[CommandSpec] = &[
    CommandSpec {
        name: "init",
        category: "Project & build",
        summary: "scaffold a lat.toml package",
        flags: &["--lib", "--bin"],
    },
    CommandSpec {
        name: "check",
        category: "Project & build",
        summary: "compile and verify, emitting CEGSS diagnostics",
        flags: &["--triple", "--json", "--first", "--mod"],
    },
    CommandSpec {
        name: "build",
        category: "Project & build",
        summary: "emit llvm/llvm-ir/lbc/c-lib/c-shared artifacts",
        flags: &[
            "--target",
            "--triple",
            "--freestanding",
            "--emit-header",
            "--mod",
            "-o",
        ],
    },
    CommandSpec {
        name: "mod",
        category: "Package",
        summary: "offline-first module and lockfile manager (§1.3)",
        flags: &["--json", "--offline"],
    },
    CommandSpec {
        name: "run",
        category: "Run & test",
        summary: "execute a .lat or .latb program in the VM",
        flags: &["--entry", "--caps", "--deterministic", "--mod"],
    },
    CommandSpec {
        name: "test",
        category: "Run & test",
        summary: "run #[test] functions and acceptance suites",
        flags: &["--suite", "--caps", "--json", "--mod", "--backend"],
    },
    CommandSpec {
        name: "verify-bundle",
        category: "Run & test",
        summary: "verify a .latb PCC container",
        flags: &["--trusted-pubkey"],
    },
    CommandSpec {
        name: "replay",
        category: "Run & test",
        summary: "verify and replay a .latr v3 trace",
        flags: &["--entry"],
    },
    CommandSpec {
        name: "conformance",
        category: "Run & test",
        summary: "run the strict/fast opcode conformance matrix",
        flags: &["--op-matrix", "--fp-mode", "--json"],
    },
    CommandSpec {
        name: "doc",
        category: "Tooling & IDE",
        summary: "render /// doc comments",
        flags: &["-o"],
    },
    CommandSpec {
        name: "format",
        category: "Tooling & IDE",
        summary: "canonical surface/SSMF formatting",
        flags: &[
            "--surface",
            "--ssmf",
            "--sizes",
            "--derived",
            "--contracts",
            "--types",
            "--check",
            "--write",
            "--json",
            "--first",
        ],
    },
    CommandSpec {
        name: "view",
        category: "Tooling & IDE",
        summary: "show human/skel/core/lir layers",
        flags: &["--human", "--skel", "--core", "--lir"],
    },
    CommandSpec {
        name: "hash",
        category: "Tooling & IDE",
        summary: "print #H, domain constants, or check hash regression",
        flags: &["--domain", "--regression"],
    },
    CommandSpec {
        name: "mcp",
        category: "Tooling & IDE",
        summary: "JSON-RPC tool contract (§13)",
        flags: &["--mask", "--stats"],
    },
    CommandSpec {
        name: "lsp",
        category: "Tooling & IDE",
        summary: "JSON-RPC language server (§13)",
        flags: &[],
    },
    CommandSpec {
        name: "audit-repo",
        category: "Audit",
        summary: "Iron Gate audit of the repository itself",
        flags: &["--std-dir", "--runtime-dir", "--json"],
    },
];

/// `--json` whitelist of §15.2 (meta `--help --json` included separately).
pub const JSON_WHITELIST: &[&str] = &[
    "check",
    "test",
    "conformance",
    "audit-repo",
    "mod",
    "--help",
];

/// Implementation-local extra flags, kept visible in `docs/tools/cli-inventory.md`
/// rather than hidden or silently accepted as normative.
const EXTRA_FLAGS: &[(&str, &[&str])] = &[
    ("check", &["--first"]),
    ("build", &["--quiet"]),
    ("run", &["--arg", "--trace"]),
    ("replay", &["--arg"]),
    ("audit-repo", &["--root"]),
    ("stats", &["--json", "--first"]),
    ("mask", &["--stats", "--json", "--first"]),
    ("doc", &["--json", "--first"]),
    (
        "format",
        &[
            "--check",
            "--write",
            "--json",
            "--derived",
            "--contracts",
            "--types",
            "--sizes",
        ],
    ),
    ("help", &[]),
    ("version", &[]),
];

/// Subcommand flags of `lat mod` (§1.3.10), in addition to `--json`/`--offline`.
const MOD_SUBCOMMANDS: &[(&str, &[&str])] = &[
    ("init", &["--module", "--lib", "--bin"]),
    ("add", &["--allow-retracted"]),
    ("tidy", &[]),
    ("upgrade", &["--all"]),
    ("download", &[]),
    ("verify", &["--online", "--require-sources"]),
    ("graph", &["--format"]),
    ("why", &[]),
    ("vendor", &[]),
    ("clean", &[]),
    ("replace", &[]),
    ("dropreplace", &[]),
    ("release-check", &["--version"]),
];

impl Args {
    pub fn parse(argv: &[String]) -> Result<Args, String> {
        let mut args = Args::default();
        let mut i = 0;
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

    pub fn values(&self, name: &str) -> Vec<String> {
        self.flags
            .iter()
            .filter(|(n, _)| n == name)
            .filter_map(|(_, v)| v.clone())
            .collect()
    }

    /// Validate command + flags + `mod` subcommand against the single table.
    pub fn validate(&self) -> Result<(), CliError> {
        let mut allowed: Vec<&str> = COMMANDS
            .iter()
            .find(|c| c.name == self.command)
            .map(|c| c.flags.to_vec())
            .unwrap_or_default();
        for (cmd, extra) in EXTRA_FLAGS {
            if *cmd == self.command {
                allowed.extend_from_slice(extra);
            }
        }
        if self.command == "mod" && !self.positional.is_empty() {
            let sub = self.positional[0].as_str();
            if let Some((_, flags)) = MOD_SUBCOMMANDS.iter().find(|(n, _)| *n == sub) {
                allowed.extend_from_slice(flags);
            }
        }
        // The tables spell flags with their dashes (`--json`, `-o`); `parse`
        // stores bare names. Compare on the bare name so the two agree.
        let allowed: Vec<&str> = allowed.iter().map(|f| f.trim_start_matches('-')).collect();
        for (name, _) in &self.flags {
            if !allowed.contains(&name.as_str()) {
                if let Some((_, _, hint)) = RETIRED_FLAGS
                    .iter()
                    .find(|(cmd, flag, _)| *cmd == self.command && *flag == name.as_str())
                {
                    return Err(usage_error(&format!(
                        "error[E1002/RETIRED_FLAG]: `{}` takes no `--{name}`; {hint}",
                        self.command
                    )));
                }
                return Err(usage_error(&format!(
                    "`{}` has no flag `--{name}`",
                    self.command
                )));
            }
        }
        Ok(())
    }

    /// The `--help --json` inventory (§13, §15.2): the partition of the 16
    /// commands, per-command flag whitelist, `--json` whitelist, schemas.
    pub fn inventory_json() -> Json {
        let commands = COMMANDS
            .iter()
            .map(|c| {
                json_object(vec![
                    ("name", Json::Str(c.name.into())),
                    ("category", Json::Str(c.category.into())),
                    ("summary", Json::Str(c.summary.into())),
                    (
                        "flags",
                        json_array(c.flags.iter().map(|f| Json::Str((*f).into())).collect()),
                    ),
                ])
            })
            .collect::<Vec<_>>();
        let categories = CATEGORIES
            .iter()
            .map(|cat| {
                let n = COMMANDS.iter().filter(|c| c.category == *cat).count();
                json_object(vec![
                    ("name", Json::Str((*cat).into())),
                    ("count", Json::Int(n as i64)),
                ])
            })
            .collect::<Vec<_>>();
        json_object(vec![
            (
                "format_version",
                Json::Int(lattice_ast::FORMAT_VERSION as i64),
            ),
            ("edition", Json::Str("3.0.6".into())),
            ("commands", json_array(commands)),
            ("categories", json_array(categories)),
            ("total_commands", Json::Int(COMMANDS.len() as i64)),
            (
                "json_whitelist",
                json_array(
                    JSON_WHITELIST
                        .iter()
                        .map(|s| Json::Str((*s).into()))
                        .collect(),
                ),
            ),
            (
                "schemas",
                json_object(vec![
                    ("check", Json::Str("diagnostic-array".into())),
                    ("test", Json::Str("suite-result".into())),
                    ("conformance", Json::Str("conformance-stats".into())),
                    ("audit-repo", Json::Str("audit-report".into())),
                    ("mod", Json::Str("package-result".into())),
                    ("--help", Json::Str("cli-inventory".into())),
                ]),
            ),
        ])
    }

    /// Human `--help` renders the same table as `--help --json`.
    pub fn help_text() -> String {
        let mut out = String::new();
        out.push_str("lat — LATTICE v3.0.6 reference toolchain (SPEC §15.2)\n\n");
        for cat in CATEGORIES {
            out.push_str(&format!("{cat}:\n"));
            for c in COMMANDS.iter().filter(|c| c.category == *cat) {
                out.push_str(&format!("  lat {:<16} {}\n", c.name, c.summary));
                if !c.flags.is_empty() {
                    out.push_str(&format!("      flags: {}\n", c.flags.join(" ")));
                }
            }
            out.push('\n');
        }
        out.push_str("NOTES\n  * 16 commands, 5 disjoint categories (§15.2).\n");
        out.push_str("  * --help --json emits this exact inventory; --json is accepted only by\n");
        out.push_str("    check, test, conformance, audit-repo, mod *, and --help.\n");
        out.push_str(
            "  * There are no relaxation flags: the profile is manifest-declared (§1.2),\n",
        );
        out.push_str("    and so is the FP contract (`[quality] fp`, §11.3).\n");
        out.push_str("  * A flag a command does not read is a usage error, never a quiet no-op.\n");
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn argv(s: &str) -> Vec<String> {
        s.split_whitespace().map(|x| x.to_string()).collect()
    }

    #[test]
    fn the_inventory_partitions_16_commands() {
        assert_eq!(COMMANDS.len(), 16);
        let mut names: Vec<&str> = COMMANDS.iter().map(|c| c.name).collect();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), 16);
        assert_eq!(
            CATEGORIES
                .iter()
                .map(|c| COMMANDS.iter().filter(|x| x.category == *c).count())
                .sum::<usize>(),
            16
        );
    }

    #[test]
    fn a_command_and_its_flags_parse() {
        let a = Args::parse(&argv("check f.lat --json --first")).unwrap();
        assert_eq!(a.command, "check");
        assert_eq!(a.positional, vec!["f.lat"]);
        assert!(a.flag("json") && a.flag("first"));
        assert!(a.validate().is_ok());
    }

    #[test]
    fn value_flags_take_the_next_token_or_an_equals_form() {
        let a = Args::parse(&argv("build f.lat --target llvm-ir -o out.ll")).unwrap();
        assert_eq!(a.value("target"), Some("llvm-ir"));
        assert_eq!(a.value("o"), Some("out.ll"));
        let b = Args::parse(&argv("build f.lat --target=llvm-ir")).unwrap();
        assert_eq!(b.value("target"), Some("llvm-ir"));
        assert!(b.validate().is_ok());
    }

    #[test]
    fn repeated_flags_are_kept_in_order() {
        let a = Args::parse(&argv("run f.lat --arg 1 --arg 2")).unwrap();
        assert_eq!(a.values("arg"), vec!["1", "2"]);
        assert!(a.validate().is_ok());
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
        for line in [
            "test f.lat --suite 1 --mod=cache --json",
            "build f.lat --target llvm-ir -o o.ll --triple t --emit-header h.h",
            "audit-repo --std-dir std/",
        ] {
            let a = Args::parse(&argv(line)).unwrap();
            assert!(
                a.validate().is_ok(),
                "{line}: {} (should be allowed in 3.0.6)",
                a.validate().unwrap_err()
            );
        }
        for line in [
            "check f.lat --lib",
            "run f.lat --allow-retracted",
            "view f.lat --json",
            "run f.lat --json",
        ] {
            let a = Args::parse(&argv(line)).unwrap();
            let err = a.validate().expect_err(line).to_string();
            assert!(err.contains("has no flag"), "{line}: {err}");
        }
    }

    #[test]
    fn mod_release_check_keeps_its_version_value() {
        let a = Args::parse(&argv("mod release-check --version 3.0.6")).unwrap();
        assert_eq!(a.value("version"), Some("3.0.6"));
        assert!(a.validate().is_ok(), "{:?}", a.validate());
    }

    #[test]
    fn mod_subcommand_flags_are_validated() {
        let a = Args::parse(&argv(
            "mod add github.com/acme/httpie --allow-retracted --json",
        ))
        .unwrap();
        assert!(a.validate().is_ok(), "{:?}", a.validate());
        // An unknown flag is rejected while parsing, before any command runs.
        assert!(Args::parse(&argv("mod tidy --bogus")).is_err());
        // A known flag on the wrong subcommand is rejected by validate().
        let c = Args::parse(&argv("mod tidy --allow-retracted")).unwrap();
        assert!(c.validate().is_err());
    }
}
