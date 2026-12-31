# LATTICE v3.0.6 — reference implementation

> **Статус.** Реализация частичная: CLI — 5 команд полностью, 11 частично,
> 0 отсутствуют. `lat mod`, `replay`, `lsp` и `conformance`
> реализованы частично; статический аудит видит 54 из 59 кодов (5 объявлены names-only). Открытых расхождений со спекой —
> 54 открытые записи `DEVIATIONS.md` (6 «не сделано», 40 «частично», 8 «осознанно»)
> при 87 закрытых. Классы тихих ошибок **executor'ов** закрыты:
> дифференциальное исполнение, валидация бэкенда, бюджет обязательств и обе
> половины сдвига (значение — D-75, величина — D-77). Поверхность §7.1 больше
> не принимается молча: `unsafe`-форма, `unsafe fn` и региональные методы дают
> `E5001/RAW_ESCAPE` (D-87 закрыт отказом, `docs/design/DIRECTION.md` §10.5), сама
> реализация слоя — D-88. Известных расхождений
> исполнителей в дереве нет, и это утверждение проверено, а не предположено:
> `format!`/`print!` расширяются в `own String` и одну запись (D-35), а
> печатные байты VM и native сравниваются, и `lat test --backend all` (это
> значение по умолчанию) сверяет три исполнителя — интерпретатор, машинный код
> и native — с отдельной фикстурой на каждую пару. Три исполнителя сравниваются
> на двух уровнях, и они названы по-разному: **доказательство формы** — матрица
> по 13 операциям и 6 предикатам на решётке операндов (0.5 с,
> `crates/lattice-vm/tests/op_semantics.rs`), **выборка** — прогон трёх
> исполнителей на бенчмарках, тестах и конформансе, потому что соединения формы
> (рёбра, кадры, арена, границы `Vec`) перебором программ не доказываются
> ([`docs/perf/JIT.md`](docs/perf/JIT.md) §7.2). Актуальные проверки и ограничения —
> в [`STATUS.md`](STATUS.md).

A Rust implementation of the LATTICE v3.0.6 specification: a statically checked
systems language with linear ownership, information-flow labels, effect and
capability tracking, cost contracts with certified proofs, choreographies, and
reverse-mode differentiation.

The implementation is derived from the specification text, with the partial
coverage and deviations recorded below — no external crates, no network access,
no LLM in the loop at build time. The workspace builds offline.

## Direction

LATTICE is built for code that **an LLM writes and a human signs off on**, so the
design goal is not "syntax a model finds easy" — models read Rust fine — but:

> **Wrong code does not compile; right code checks locally.**

"Locally" is about the reviewer: understanding a claim should need a function,
its types and its declared contracts, not the repository. Three pillars make that
true rather than aspirational, and all three are properties of the build now, not
habits — they were deviations until they were closed:

| Pillar | What it means now | Closed as |
|---|---|---|
| differential execution | two executors are an oracle, not a spare implementation: `lat test` runs every `#[test]` in both and a divergence is `E5005/DIVERGENCE`, not silence | D-70 |
| translation validation of the backend | expansion is untrusted and re-checked (`gate_cert`); the LLVM backend is now validated cell by cell against the VM, because trusting it wholesale is how a signed/unsigned comparison went on to read past a `Vec` boundary | D-71 |
| bounded, local obligations | a cheap-to-verify language: an obligation provable only from a long chain is a design defect, not a hard program — the solver's cost per obligation is constant (≈0.47 ms) | D-72 |

The same document sets the surface rules (no gratuitous keyword collisions,
symmetry between affordances, diagnostics that name the fix), treats module
architecture as a checked property rather than a review habit, and describes one
language for both ends: validated C-ABI binds at the bottom, and — instead of a
new syntax for HTML/CSS — a typed UI library whose layout invariants are
obligations, delivered to a browser as `.latb` with an IDL-checked host ABI (the
direction, not shipped: one binary format and a host that grants rights, D-95;
the suspension driver itself landed — strands, `task::scope` nursery, D-104
closed 2026-12-30).
The language's own boundary is checked, not just declared: `lat audit-repo`
runs `language-purity`, which requires the four crates §0.1(5) calls pure
(`lattice-ast`, `lattice-parser`, `lattice-core`, `lattice-lir`) to contain
none of ten consumer words — a framework or a product named in the core is a
failed gate, not a style note. The one domain *form* the core used to carry is
gone: `matmul` was a declared `Op` that nothing could erase or execute, so it was
removed on 2026-12-29 and §5's tensor group became a `stdx::linalg` task (D-10).
`#[diff]`/`Diff` stay, because differentiation is a claimed capability of the
language; `chor`'s injected `net` is what §9 mandates, with the transport itself
in `stdx::chor` (`docs/design/DIRECTION.md` §10.7).

See [`docs/design/DIRECTION.md`](docs/design/DIRECTION.md) (Russian, like `STATUS.md`).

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
lat test program.lat               # runs #[test] functions on all executors by default (--backend)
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
unavailable. The code follows the *kind* of failure, never the text of a
message: `crates/lattice-cli/src/error.rs` carries it in the type, so a missing
input file is `E1001/IO`, exit 1, in every command (D-85).

There are no relaxation flags: the profile is manifest-declared (§15.2), never a
command-line mood — and so is the floating-point contract, `[quality] fp =
"strict" | "fast"` (§11.3, D-84). `lat build --fp-mode` is retired and answers
`E1002/RETIRED_FLAG` naming that key; only `lat conformance` still takes
`--fp-mode`, because its job is to run both modes and compare them.

## CI

The gate is [`.github/workflows/ci.yml`](.github/workflows/ci.yml): one job on
GitHub's runner, `fmt --check` → `cargo clippy --workspace --all-targets` →
`scripts/test-parallel.sh` → `lat audit-repo` → `scripts/native-check.sh`. The
workflow enforces `RUSTFLAGS=-D warnings`; the native script checks what the host
toolchain can actually do.

The test step is **one build, then the test binaries in a pool** — `2 × cores`
of them at once, the ones that mostly wait first (`reactor_driver` waits on
loopback sockets: 2 000 partial-header connections after D-138, was 10 000).
Measured 2026-12-31: `cargo test` runs the binaries one at a time, and that step
was **202–203 s** of a **238 s** job; with the pool it became **169–180 s**, of
which the run itself was **74–78 s**. After D-138 cut the five long poles
(consolidated fixtures, one cached audit instead of three, parallel stdlib
examples and a loopback wait between backend restarts), the same cold-sccache
step runs **118 targets in 71.3 s** (run 52931524715) and `lat audit-repo` on
two cores dropped **14.65 s → 8.14 s** with identical verdicts.

`target/` cannot be cached here (a fresh checkout stamps every source with a new
mtime and cargo compares mtimes, so a restored `target/` is dirty by
construction), but a *content-hash* compiler cache can, so the build goes through
`sccache` with its directory restored by `actions/cache`. The runner image has no
`sccache`, so the action fetches it, and a probe compiles a one-line program
through it before anything is enabled — a cache that can turn the gate red is
worse than no cache. A single push runs the gate **once**: `push` is limited to
`main`, because `push` plus `pull_request` used to start two runs on the same
commit, and the pair once disagreed about the same tree.

`fmt --check` and `clippy` also run in the development container, which has a
`rustc`/`cargo` wheel and no rustup:
[`scripts/rust-toolchain.sh`](scripts/rust-toolchain.sh) assembles the same
components from their npm distribution archives (`rustc`, `rust-std`, `clippy`,
`rustfmt`, pinned to one release — `clippy-driver` and `rustfmt` load
`librustc_driver-<hash>.so` from the toolchain, so versions cannot be mixed), and
`scripts/fmt-check.sh` / `scripts/clippy-check.sh` run them exactly as Cargo
would. When CI does report a formatting failure, the step lists each hunk as an
annotation and puts the whole diff in the step summary, so the expected text is
readable without downloading the log.

What made it fast, measured rather than assumed:

| Choice | Effect |
|---|---|
| one job, no matrix | the 15 dependency-free crates compile once; a matrix would pay setup per job |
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
# vm == llvm (derive)          ok (15)
# vm == llvm (loop state)      ok (16 from both)
# vm == llvm (derived body)    ok (48 from both)
# vm == llvm (string)          ok (22 from both)
# vm == llvm (string buffer)   ok (47 from both)
# vm == llvm (vector)          ok (26 from both)
# vm run pow10(3)              ok (1000)
```

Without a container runtime or a package manager there is still a way to get a
C/LLVM compiler: `pip install --user ziglang` ships `zig`, whose `zig cc` is a
clang driver. The local check in `STATUS.md` used the installed clang-compatible
driver (in this snapshot `clang 22.1.8`, the `ziglang` bootstrap); `llvm-as` was
absent and is optional. An older snapshot used `clang 18.1.6`, which is history,
not a claim about the current host. On the current host, `lat conformance --op-matrix all` compares
**27510** strict cases with LLVM (`green`, exit 0), and `--fp-mode fast`
compares **28434** cases, including 72 ordered scalar reduction γ-samples.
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

- [`docs/design/DIRECTION.md`](docs/design/DIRECTION.md) — why the language is shaped this way,
  the rules that follow from it, and the order of work (D-70/D-71/D-72 first).
- [`docs/design/COST-AUTO.md`](docs/design/COST-AUTO.md) — synthesized cost bounds
  everywhere (author decision, 2026-12-30): an omitted dimension or `<= auto`
  is derived worst-path over the lowered CFG, materialised into `CoreFn.cost`
  before `#H`, and refused (`E4008`) at a contract boundary when it cannot be
  derived; Phases A–C landed (scaled literals and `--sizes`, synthesis of
  `time`/`work`/`mem`, the opt-in `span` critical-path dimension, and the §4.7
  `mem` peak algebra over the container capacity policy).
- [`docs/design/ASYNC.md`](docs/design/ASYNC.md) — strands, not futures: the
  surface `async`/`await`/`Future` was removed (D-104, `E1002/ASYNC_REMOVED`);
  suspension is an effect called directly in direct style, and concurrency is
  born only in a `task::scope` nursery. Driver, nursery and the native poll
  protocol landed 2026-12-30.
- [`STATUS.md`](STATUS.md) — what works and on what evidence, claim by claim.
- [`DEVIATIONS.md`](DEVIATIONS.md) — every known gap against the spec, stated;
  the index at the top is checked against the entries by `tests/deviations.rs`.
- [`docs/tools/cli-inventory.md`](docs/tools/cli-inventory.md) — the §15.2 contract row by
  row: every command and flag, marked present / partial / stub / absent, with
  the command that shows it (pinned by `tests/cli_inventory.rs`).
- [`docs/design/DERIVED.md`](docs/design/DERIVED.md) — how much of a body a contract can
  actually supply (`derived;`), measured, and why a constraining contract is not
  derived (D-73).
- [`docs/design/TYPES.md`](docs/design/TYPES.md) — how types are kept from walling up the
  source: a measured budget on type text, `type` names as the only composite in a
  signature, `some`/closed `any` instead of `dyn`, and the three tiers of what
  `lat fmt` may write back (D-118).
- [`docs/design/TESTABILITY.md`](docs/design/TESTABILITY.md) — how a test replaces the world
  without dependency injection: `eff`/`provides` as dual clauses, providers as a
  configuration fact with no `dyn`, `std::sim`, and what is still missing.
- [`docs/design/TESTING.md`](docs/design/TESTING.md) — testability from the core (D-128): a
  proof-debt registry instead of coverage percent, properties generated from
  contract cells, differential provider checks, and fuzzing of the toolchain
  itself — obligation-driven testing, phased T0–T5.
- [`docs/design/FORMATTER.md`](docs/design/FORMATTER.md) — the formatter rewrite concept
  (D-130): from the greedy token automaton to documents-with-width (tokens →
  Doc groups → Wadler rendering), with the literature survey and the phased plan;
  the enum/attribute stopgap has already landed.
- [`docs/design/EXAMPLES.md`](docs/design/EXAMPLES.md) — examples as sandboxed files
  (D-131): an `examples/` tree mirroring module paths instead of raw-string
  attributes amid code, the `expect:` contract, execution under sim providers,
  and the L0–L3 verification ladder.
- [`docs/design/ROADMAP.md`](docs/design/ROADMAP.md) — every open task grouped by
  dependency layer, from type/ABI foundations up to platforms and full §16
  evidence (D-02), with the nearest queue derived from the graph.
- [`docs/tools/constants.md`](docs/tools/constants.md) — the §2.4 domain constants; the
  binary values are cross-checked by `lat audit-repo`.
- [`docs/tools/DIAGNOSTICS.md`](docs/tools/DIAGNOSTICS.md) — every error code: what it
  enforces and the move that satisfies it (generated from
  `lattice-tool/src/explain.rs`, pinned by `tests/docs.rs`).
- [`docs/tools/DEBUGGING.md`](docs/tools/DEBUGGING.md) — the eighteen `LAT_*` environment
  switches (thirteen debug dumps and logs, five configuration) and exactly what
  each does.
- [`docs/perf/BENCH.md`](docs/perf/BENCH.md) — VM against native and against a JavaScript
  engine, measured: the nine programs in `scripts/bench/`, the harnesses
  (`scripts/bench/run.sh`, `scripts/bench/js.sh`), the numbers, and the three
  ceilings that set their sizes (step budget, arena, the native stack at `-O0`).
- [`docs/design/SPECIALISATION.md`](docs/design/SPECIALISATION.md) — what the interpreter
  literature says about the order of magnitude this VM is missing (Ertl & Gregg,
  Casey et al., Piumarta & Riccardi, and a 2026 static-types/bytecode paper with
  its cost model), measured against our own counters: a fifth to two fifths of
  every instruction the VM executes is a literal load, so the lever was the
  instruction count at erasure (S1, −34.7 % on `arith`) rather than another
  nanosecond inside the dispatch loop — and S3/S4 are not built because their
  effect is below the noise band.
- [`docs/design/PIPELINE.md`](docs/design/PIPELINE.md) — the layers one program passes through
  (surface → Core SSMF → LIR → LLVM IR), what each one holds and drops, and the
  `.latb` envelope byte for byte: which hash promises what, what the payload is
  (`FORMAT_VERSION=3` + `LATTICE_LIR=5` code — the only form `build --target lbc`
  writes since the source form was removed, D-126), and how the loader checks it
  without a frontend (linear validator plus the §11.4 certificate bundle).
- [`docs/design/EXECUTION.md`](docs/design/EXECUTION.md) — how a program actually reaches an
  answer (`.lat` or `.latb` → check → LIR → the interpreter), where the
  interpreter's nanoseconds go (≈105 ns per region entry against ≈40 ns per
  instruction), and what each speed lever bought: the flat frame, borrowed
  operands, an aggregate moved across a region edge rather than copied, the
  pre-computed payload, certificates — and the closed JIT last, plus the
  measurement that rejected each of the eight things that did not work.
- [`docs/design/REACTOR.md`](docs/design/REACTOR.md) — the network reactor: per-core
  share-nothing io_uring rings, provided-buffer pools with unconditional `bid`
  return, certified slicing from ASYNC carried into the harvest loop, and the
  R1 fake → R2 epoll → R3 io_uring build order.
- [`stdlib/README.md`](stdlib/README.md) — which §12 layers exist (`core`, `std`),
  which do not (`stdx`), and the test that keeps every library file checking.
- [`corpus/CASES.md`](corpus/CASES.md) — minimal checker reproductions and the
  other regression suites ([`suite1_4`](corpus/suite1_4/README.md),
  [`suite31`](corpus/suite31/README.md)); normative §14 programs remain in the
  specification.
- [`AGENTS.md`](AGENTS.md) — how to build and test in a fresh sandbox, and the
  rules a change is reviewed against.
- [`docs/design/SYNTAX.md`](docs/design/SYNTAX.md) — the single contained-extensibility
  mechanism: `surface` (pattern rules plus grammar productions, `context`/`bind`/`bound`
  clauses, named captures), written 2026-12-30 and closed as D-106; `macro` and
  `syntax` keywords are gone, the word `macro` is an ordinary identifier again.
- [`docs/design/WEB.md`](docs/design/WEB.md) — why a Next.js-shaped framework must be a plain
  `.lat` library here, and what the language still lacks for that: structural
  derivation without a compiler plugin, sealable invariants, expression macros and
  live `syntax` blocks, a capped build step, then the runtime seam — each hole
  with the output that shows it, plus the one state pattern the language can
  certify (Model–Msg–update–view) and a check per work item.
- [`docs/design/AI.md`](docs/design/AI.md) — what "AI" is as a statement about a program: a
  term whose cost, symmetry and derivative structure can be checked before a run.
  It measures the three pillars against this tree today — the cost clause is
  checked for growth, against constant minima, and synthesized where omitted
  (COST-AUTO; symbolic declared bounds are still judged by mention outside
  trait fitting), quantified properties hold only over the arithmetic
  fragment, and the differentiation crate has no pipeline stage — and it sets the
  four stages that would make the claim checkable.
- [`docs/perf/JIT.md`](docs/perf/JIT.md) — which kind of JIT this architecture can
  actually use (regional template JIT with registers, not copy-and-patch), what
  the literature says in numbers, and the staged plan with kill criteria.
- [`docs/design/ML.md`](docs/design/ML.md) — where ML may advise outside the TCB and where
  invariants forbid it: solver cascade ordering by a learned ranker (concept A,
  with a pre-registered A/B protocol and its results), repair hints (B), and
  gate test selection (C).

The historical stage-by-stage review log lived in `REVIEW.md`, and the pre-fix
review evidence in `REVIEW-FINDINGS.md`; both were removed once every defect in
them had become a closed `D-xx` record with its date and evidence. History is
`git log`; the current state is `STATUS.md`.
