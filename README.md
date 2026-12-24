# LATTICE v3.0.1 — reference implementation

A Rust implementation of the LATTICE v3.0.1 specification: a statically checked
systems language with linear ownership, information-flow labels, effect and
capability tracking, cost contracts with certified proofs, choreographies, and
reverse-mode differentiation.

Everything is implemented from the specification text — no external crates, no
network access, no LLM in the loop at build time. The workspace builds offline.

## Quick start

```bash
cargo build --workspace --all-targets     # 0 warnings
cargo test --workspace                    # the whole suite
cargo run -p lattice-cli --bin lat -- audit-repo --root .
```

```bash
lat check program.lat              # CEGSS one-liners, exit 1 on rejection
lat check program.lat --json       # the §13 machine-readable contract
lat run program.lat --entry main --arg 20 --arg 22
lat test program.lat               # runs #[test] functions in the VM
lat view program.lat --ssmf        # stable, unbounded SSA naming
lat stats program.lat --json
lat mask program.lat --stats
lat doc program.lat -o docs/
lat format program.lat --check
lat build program.lat --target llvm-ir -o out.ll
```

Exit codes: `0` clean, `1` the program was rejected (or a test failed), `2` the
command line itself was wrong. There are no relaxation flags: the profile is
manifest-declared (§15.2), never a command-line mood.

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
- [`REVIEW.md`](REVIEW.md) — the stage-by-stage review log, including defects
  found and fixed by review.
- [`PLAN.md`](PLAN.md) — the seven-stage plan.
