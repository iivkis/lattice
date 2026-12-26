# LATTICE v3.0.6 — reference implementation

> **Статус.** Реализация частичная: CLI — 3 команды полностью, 13 частично,
> 0 отсутствуют. `lat mod`, `verify-bundle`, `replay`, `lsp` и `conformance`
> реализованы частично; статический аудит видит 47 из 58 кодов (он не сканирует
> `lattice-cli`). Актуальные проверки и ограничения — в [`STATUS.md`](STATUS.md)
> и [`DEVIATIONS.md`](DEVIATIONS.md) (D-33 и далее).

A Rust implementation of the LATTICE v3.0.6 specification: a statically checked
systems language with linear ownership, information-flow labels, effect and
capability tracking, cost contracts with certified proofs, choreographies, and
reverse-mode differentiation.

The implementation is derived from the specification text, with the partial
coverage and deviations recorded below — no external crates, no network access,
no LLM in the loop at build time. The workspace builds offline.

## Quick start

```bash
cargo build --workspace --all-targets     # no external crates
cargo test --workspace --all-targets      # the whole suite
cargo run -p lattice-cli --bin lat -- audit-repo --root .
```

```bash
lat check program.lat              # CEGSS one-liners, exit 1 on rejection
lat check program.lat --json       # the §13 machine-readable contract
lat run program.lat --entry main --arg 20 --arg 22
lat test program.lat               # runs #[test] functions in the VM
lat format program.lat --ssmf      # stable, unbounded SSA naming
lat stats program.lat --json       # developer helper (§13), outside the 16 commands
lat mask program.lat --stats       # developer helper (§13)
lat doc program.lat               # single-file Markdown; directory/std input is unsupported
lat format program.lat --check     # documented formatting extension
lat build program.lat --target llvm-ir -o out.ll
lat conformance --op-matrix all    # VM vs LLVM; clang required
```

Exit codes: `0` clean, `1` the program was rejected (or a test failed), `2` the
command line itself was wrong, `3` a command or required conformance side is
unavailable. There are no relaxation flags: the profile is manifest-declared
(§15.2), never a command-line mood.

## CI

The gate is [`.github/workflows/ci.yml`](.github/workflows/ci.yml): one job on
GitHub's runner, `fmt --check` → `cargo clippy --workspace --all-targets` →
`cargo test --workspace --all-targets` → `lat audit-repo` →
`scripts/native-check.sh`. The workflow enforces `RUSTFLAGS=-D warnings`; the
native script checks what the host toolchain can actually do.

What made it fast, measured rather than assumed:

| Choice | Effect |
|---|---|
| one job, no matrix | the 14 dependency-free crates compile once; a matrix would pay setup per job |
| no toolchain action | the runner already has current stable Rust; installing another cost 12 s of a 58 s job |
| no `target/` cache | cargo freshness is mtime-based and a fresh checkout is newer than anything restored — the cache stored 936 bytes, i.e. nothing |
| `CARGO_PROFILE_*_DEBUG=0` | build 21 s → 13 s, `target/` 508 MB → 96 MB (benchmarked on the runner itself) |
| `concurrency: cancel-in-progress` | a superseded push's run dies instead of queueing |
| `CARGO_NET_OFFLINE=true` | "no external crates" is a gate, not a sentence |

Required-status-check configuration is a repository-administrator setting; this
documentation pass did not change repository settings.

## Container

The workspace needs only cargo, but the native targets (§11.2) need clang and
lld, and the VM/LLVM differential (§11.4) needs both. The image pins them:

```bash
scripts/test-in-container.sh          # podman or docker: fmt + build + test + audit
scripts/test-in-container.sh image    # the runtime image (`lat` as ENTRYPOINT)
scripts/test-in-container.sh run run stdlib/std/numeric.lat --entry pow10 --arg 3
scripts/test-in-container.sh shell    # interactive, the sources mounted at /src
```

The `test` stage of the `Containerfile` runs the pipeline at image build time, so
an image that builds has passed the suite. `CONTAINER_RUNTIME=…` overrides the
runtime, `RUST_IMAGE=…` the base.

What the host toolchain can do — and cannot — is measured, not assumed:

```bash
scripts/native-check.sh
# IR compiler                  clang
# llvm-as                      MISSING (optional: text IR is verified in-process)
# emit IR (single region)      ok
# compile IR (clang)           ok
# emit IR (two regions)        ok
# emit IR (loop)               ok
# native exe (clang)           ok — add(3, 4) => 7
# native entry ABI             ok — 20 + 22 => 42; missing argument => 2
# vm == llvm (clang)           ok (7; archive verified)
# vm run pow10(3)              ok (1000)
```

Without a container runtime or a package manager there is still a way to get a
C/LLVM compiler: `pip install --user ziglang` ships `zig`, whose `zig cc` is a
clang driver. The local check in `STATUS.md` used the installed clang-compatible
driver (in this snapshot `clang 18.1.6`, Zig bootstrap); `llvm-as` was absent and
is optional. On the current host, `lat conformance --op-matrix all` compares
**13266** strict cases with LLVM (`green`, exit 0), and `--fp-mode fast`
compares **13728** cases, including 36 ordered scalar reduction γ-samples.
Without clang the required native side is reported as `unchecked` (exit 3).
These are host measurements, not a claim of complete §11.4/§16 conformance.

## Layout

| Crate | Role |
|---|---|
| `lattice-ast`, `lattice-parser` | spans and the four-digit diagnostic taxonomy (§15), tokens (§2), Surface AST (§3), Core SSMF (§5), `#H` hashing (§2.4) |
| `lattice-core`, `lattice-solver` | the TCB: linearity/IFC, NbE, cost algebra, certificate checking; eight certifying tactics |
| `lattice-expand` | `#[cfg]`, macros, visibility, traits, capture analysis, `§4` checks, lowering to Core, policy gates (§8) |
| `lattice-lir`, `lattice-runtime`, `lattice-exec`, `lattice-vm` | erasure (§11.1), `.latr` v3 traces, executors and timers, the PCC `.latb` container and its interpreter |
| `lattice-llvm`, `lattice-chor`, `lattice-diff` | LIR → LLVM IR (§11.2), EPP and the §9 laws, VJP and Revolve (§10) |
| `lattice-tool`, `lattice-cli` | the §13 tooling contract and the `lat` binary (§15.2) |

## Documentation

- [`STATUS.md`](STATUS.md) — what works and on what evidence, claim by claim.
- [`DEVIATIONS.md`](DEVIATIONS.md) — every known gap against the spec, stated.
- [`docs/cli-inventory.md`](docs/cli-inventory.md) — the §15.2 contract row by
  row: every command and flag, marked present / partial / stub / absent, with
  the command that shows it (pinned by `tests/cli_inventory.rs`).
- [`REVIEW.md`](REVIEW.md) — the historical stage-by-stage review log, including
  defects found and fixed by review.
- [`REVIEW-FINDINGS.md`](REVIEW-FINDINGS.md) — retained pre-fix review evidence;
  use [`STATUS.md`](STATUS.md) for the current state.
- [`corpus/CASES.md`](corpus/CASES.md) — minimal checker reproductions and the
  other regression suites; normative §14 programs remain in the specification.
- [`PLAN.md`](PLAN.md) — the implementation plan and its current follow-up scope.
