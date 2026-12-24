# §16 suite 31 — grammar and configuration

Suite 31 is a list, so this directory is that list with a verdict per row:

> parser-generator decision-point conformance (§3.1 (a)–(c)) incl. soft keywords
> as names, `#[cfg]` cross-target (`SockAddrIn`), `lat.toml/lock` multi-file
> build, `#[test]` run

Every fixture is checked by `cargo test -p lattice-cli --test suite31`, which
pins the verdict *and* the diagnostic code, so a row flips when behaviour
changes rather than when someone remembers.

## The table

| §16 element | Fixture | Verdict | What it measures |
|---|---|---|---|
| §3.1 (a) block items | `a_if_value_stmt.lat` | `E2001/VALUE_STMT` | a block-like expression as a statement without `;` must have type `()` or `!` |
| | `a_if_unit_stmt.lat` | clean | the same shape with a unit body is legal |
| | `a_no_semi.lat` | `E1002` | any other expression without `;` or `}` is a parse error |
| | `a_block_tail.lat` | clean | a block in value position keeps its tail |
| §3.1 (b) generic arguments | `b_generic_args.lat` | clean | `Arr[T, n]` parses `T` as a type and `n` as a constant expression; `a[i]` parses `i` as an expression — declared kinds decide, not tokens |
| §3.1 (c) macro invocations | `c_macro_item.lat` | clean | `IDENT "!" BalancedDelimiter` at item level expands |
| | `c_macro_expr.lat` | `E1003/UNEXPANDED` | an *expression*-level invocation is recognised (two-token lookahead) but not expanded — **D-25** |
| §2.1 soft keywords | `soft_keywords.lat` | clean | all eighteen (`requires`, `ensures`, `eff`, `cost`, `state`, `inv`, `meas`, `init`, `by`, `with`, `cap`, `as`, `in`, `where`, `ref`, `own`, `forall`, `exists`) as function names, parameter names and `let` bindings |
| §3.2 `#[cfg]` expression | `cfg_expr.lat` | clean | precedence `!` > `&&` > `||`, parentheses, the comma sugar of the general attribute form |
| | `cfg_unknown_fact.lat` | `E1005/CFG_UNKNOWN_FACT` | an unknown fact is never silently false |
| §3.2 cross-target | `cfg_target.lat` + `--triple x86_64-unknown-linux-gnu` | clean | the linux `fill`/`describe` pair is selected |
| | `cfg_target.lat` + `--triple x86_64-pc-windows-msvc` | clean | the windows pair is selected |
| §3.2 + §8 dead roots | `cfg_dead_root.lat` + linux | clean | a cfg-disabled item does not participate in later stages |
| | `cfg_dead_root.lat` + windows | `E7001/DEAD_DECL` | …and is an ordinary unreachable function when enabled |
| `#[test]` run | `test_attr.lat` | `1 passed, 1 failed` | `lat test` runs `#[test]` functions and fails on a false `ensures` |
| `lat.toml`/`lat.lock` multi-file build | `blocks/` (built by the test) | **blocked**, loudly | see below |

`--triple` is what makes the cross-target rows possible: it is parsed into the
four normative facts (`os`, `arch`, `freestanding`, `test`) by
`lattice_expand::cfg::TargetFacts::from_triple`, and an unknown triple is a
usage error rather than a silent fall-back to the host.

## The blocked half

The multi-file build needs the rest of D-06 (crate graph, `lat.lock`). It is
blocked *loudly*, which is the only useful kind of blocked:

- a `[dependencies]` section is refused by the manifest loader —
  `E1002/MANIFEST` naming D-06 — instead of compiling against an empty graph;
- `mod helper;` (an external module file) is refused — `E1002/MODULE_FILE`,
  again naming D-06 — instead of becoming an empty module that quietly resolves
  nothing;
- an *inline* `mod helper { … }` is a single-file construct and does work.

So the suite's multi-file row reads "blocked and rejected", not "blocked and
green". When D-06 closes, the two diagnostics disappear and this table's row
changes in the same commit.

## What the suite does not claim

- **Cross-*cfg* is measured; cross-*codegen* is not.** `--triple` selects the
  facts `#[cfg]` evaluates against, and that is tested on both sides. Nobody
  checks that `lat build --triple aarch64-apple-darwin` emits code for that
  target — the triple reaches the LLVM target string, and no test compares the
  output across targets. Writing "cross-target" without that qualifier would
  claim the second half too.

- Only the three named §3.1 decision points are exercised. The claim "LL(1)
  everywhere else" is a statement about the grammar, and its conformance would
  need a generated conflict table (`lat mcp --mask --stats`, absent — D-24).
- Soft keywords are shown to work as names; the *contextual* half (that they are
  still recognised as clauses in clause position) is covered by every other
  fixture in the repository, which uses `eff`/`cost`/`requires`/`inv` on every
  function.
- `#[cfg]` is evaluated against four facts; feature gating
  (`#[cfg(feature = "…")]`) has a fact slot but no CLI surface.
