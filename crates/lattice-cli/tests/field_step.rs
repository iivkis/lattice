//! The `field`/`step` simulation mechanism (`docs/SIMULATION.md` §4.1,
//! §4.3): a `field` declaration expands to a struct of `Arr[T, N]`
//! columns, and `step src -> dst { … }` lowers to a synchronous sweep
//! whose neighbour reads are boundary-adjusted by the field's declared
//! edge policy.
//!
//! What is pinned here, per scenario, on all three executors (VM run,
//! native exit code, and `lat test --backend all`):
//!
//! * Torus wrap: `src[i - 1]` at `i = 0` reads the last cell, and
//!   `src[i + 1]` at `i = N - 1` reads cell 0 — the boundary logic is
//!   generated regions, so no SMT search over user arithmetic proves
//!   the indices in bounds.
//! * Clamp reads the edge cell itself (zero flux); `Fixed(v)` reads
//!   the declared literal past the seam.
//! * A symbolic population (`[const N: u64]`, `N` known only at the
//!   call) takes the same path: the size is read off the source column
//!   once, and the multi-column/multi-write body still writes every
//!   cell exactly once.
//! * The degenerate `N = 1` torus: both neighbours are the cell itself.
//!
//! And the refusals the mechanism exists to state: reading the
//! destination, writing the source, a shifted write, one buffer for
//! both sides, an unwritten column, a read outside the declared
//! radius, stepping a non-field, and a constant cost bound on a
//! generic step (D-109 attribution to the size parameter).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-field-step-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// VM prints the returned value; native returns it as the exit code;
/// `lat test --backend all` runs the `#[test]` twin on vm+jit+native.
fn all_legs(name: &str, src: &str) {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "VM run failed: {}", text(&o));
    assert_eq!(
        String::from_utf8_lossy(&o.stdout).trim(),
        "42",
        "VM printed where the program returns 42"
    );
    let exe = p.with_extension("native");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "native build failed: {}",
        text(&o)
    );
    let out = Command::new(&exe).output().expect("run native program");
    assert_eq!(out.status.code(), Some(42), "native disagrees with the VM");
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "all"]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "backend-all test failed: {}",
        text(&o)
    );
    assert!(
        text(&o).contains("passed, 0 failed"),
        "backend-all summary: {}",
        text(&o)
    );
}

fn rejected(name: &str, src: &str, subcode: &str) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_ne!(o.status.code(), Some(0), "check unexpectedly accepted");
    assert!(
        text(&o).contains(subcode),
        "expected {subcode} in: {}",
        text(&o)
    );
}

const TOR: &str = r#"field Heat1D[const N: u64] {
    temp: f64,
    edge: Tor,
    nbr: Nbr1,
}

fn main() -> i32 {
    let src: Heat1D[8] = Heat1D { temp: [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] };
    let mut dst: Heat1D[8] = Heat1D { temp: [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] };
    step src -> dst {
        dst.temp[i] = src.temp[i - 1] + src.temp[i] + src.temp[i + 1];
    };
    if dst.temp[0] == 1.0 && dst.temp[1] == 1.0 && dst.temp[2] == 1.0 && dst.temp[3] == 0.0 {
        42i32
    } else {
        7i32
    }
}

#[test]
fn tor_wraps() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
  let src: Heat1D[8] = Heat1D { temp: [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] };
  let mut dst: Heat1D[8] = Heat1D { temp: [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0] };
  step src -> dst {
    dst.temp[i] = src.temp[i - 1] + src.temp[i] + src.temp[i + 1];
  };
  dst.temp[0] == 1.0 && dst.temp[1] == 1.0 && dst.temp[2] == 1.0 && dst.temp[3] == 0.0
}
"#;

const EDGES: &str = r#"field ClampF[const N: u64] {
    temp: f64,
    edge: Clamp,
    nbr: Nbr1,
}
field FixedF[const N: u64] {
    temp: f64,
    edge: Fixed(9.0),
    nbr: Nbr1,
}

fn shifted() -> bool {
  let src: ClampF[4] = ClampF { temp: [1.0, 2.0, 3.0, 4.0] };
  let mut dst: ClampF[4] = ClampF { temp: [0.0, 0.0, 0.0, 0.0] };
  step src -> dst {
    dst.temp[i] = src.temp[i - 1];
  };
  dst.temp[0] == 1.0 && dst.temp[1] == 1.0 && dst.temp[2] == 2.0 && dst.temp[3] == 3.0
}

fn main() -> i32 {
    let src: FixedF[4] = FixedF { temp: [1.0, 2.0, 3.0, 4.0] };
    let mut dst: FixedF[4] = FixedF { temp: [0.0, 0.0, 0.0, 0.0] };
    step src -> dst {
        dst.temp[i] = src.temp[i + 1];
    };
    if shifted() && dst.temp[0] == 2.0 && dst.temp[3] == 9.0 {
        42i32
    } else {
        7i32
    }
}

#[test]
fn clamp_reads_edge_cell() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
  shifted()
}

#[test]
fn fixed_reads_declared_value() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
  let src: FixedF[4] = FixedF { temp: [1.0, 2.0, 3.0, 4.0] };
  let mut dst: FixedF[4] = FixedF { temp: [0.0, 0.0, 0.0, 0.0] };
  step src -> dst {
    dst.temp[i] = src.temp[i + 1];
  };
  dst.temp[0] == 2.0 && dst.temp[1] == 3.0 && dst.temp[2] == 4.0 && dst.temp[3] == 9.0
}
"#;

const GENERIC: &str = r#"field Wave1D[const N: u64] {
    u: f64,
    v: f64,
    edge: Tor,
    nbr: Nbr1,
}

fn diffuse[const N: u64](src: &Wave1D[N], dst: Wave1D[N]) -> Wave1D[N]
  requires N > 0
  eff() cost(time <= 8192 * (N + 1), work <= 8192 * (N + 1), mem <= 8192 * (N + 1))
{
  let mut dst = dst;
  step src -> dst {
    dst.u[i] = src.u[i - 1] + src.u[i + 1] - 2.0 * src.u[i] + src.v[i];
    dst.v[i] = src.u[i];
  };
  dst
}

fn main() -> i32 {
    let src: Wave1D[5] = Wave1D { u: [0.0, 1.0, 0.0, 0.0, 0.0], v: [0.5, 0.25, 0.0, 0.0, 0.0] };
    let dst0: Wave1D[5] = Wave1D { u: [0.0, 0.0, 0.0, 0.0, 0.0], v: [0.0, 0.0, 0.0, 0.0, 0.0] };
    let out = diffuse(&src, dst0);
    if out.u[0] == 1.5 && out.v[1] == 1.0 && out.v[4] == 0.0 {
        42i32
    } else {
        7i32
    }
}

#[test]
fn generic_symbolic_size() -> bool
  eff() cost(time <= 131072, work <= 131072, mem <= 131072)
{
  let src: Wave1D[5] = Wave1D { u: [0.0, 1.0, 0.0, 0.0, 0.0], v: [0.5, 0.25, 0.0, 0.0, 0.0] };
  let dst0: Wave1D[5] = Wave1D { u: [0.0, 0.0, 0.0, 0.0, 0.0], v: [0.0, 0.0, 0.0, 0.0, 0.0] };
  let out = diffuse(&src, dst0);
  out.u[0] == 1.5 && out.v[1] == 1.0 && out.v[4] == 0.0
}

#[test]
fn single_cell_torus() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
  let src: Wave1D[1] = Wave1D { u: [2.0], v: [3.0] };
  let dst0: Wave1D[1] = Wave1D { u: [0.0], v: [0.0] };
  let out = diffuse(&src, dst0);
  out.u[0] == 3.0 && out.v[0] == 2.0
}
"#;

#[test]
fn torus_wrap_on_all_executors() {
    all_legs("tor", TOR);
}

#[test]
fn clamp_and_fixed_edges_on_all_executors() {
    all_legs("edges", EDGES);
}

#[test]
fn generic_two_column_step_on_all_executors() {
    all_legs("generic", GENERIC);
}

const NEG_HEAD: &str = r#"field F[const N: u64] {
    temp: f64,
    edge: Tor,
    nbr: Nbr1,
}
fn main() -> i32 {
    let src: F[4] = F { temp: [1.0, 2.0, 3.0, 4.0] };
    let mut dst: F[4] = F { temp: [0.0, 0.0, 0.0, 0.0] };
"#;
const NEG_TAIL: &str = r#"
    42i32
}
"#;

fn neg(body: &str) -> String {
    format!("{NEG_HEAD}    {body};{NEG_TAIL}")
}

#[test]
fn refusals_state_the_contract() {
    rejected(
        "read-dst",
        &neg("step src -> dst { dst.temp[i] = dst.temp[i - 1]; }"),
        "STEP_READ_DST",
    );
    rejected(
        "write-src",
        &neg("step src -> dst { src.temp[i] = src.temp[i]; dst.temp[i] = src.temp[i]; }"),
        "STEP_WRITE_SRC",
    );
    rejected(
        "shifted-write",
        &neg("step src -> dst { dst.temp[i + 1] = src.temp[i]; }"),
        "STEP_WRITE_INDEX",
    );
    rejected(
        "same-buffer",
        &neg("step src -> src { src.temp[i] = src.temp[i]; }"),
        "STEP_SAME_BUFFER",
    );
    rejected(
        "radius",
        &neg("step src -> dst { dst.temp[i] = src.temp[i - 2]; }"),
        "STEP_RADIUS",
    );
    rejected(
        "bad-index",
        &neg("step src -> dst { dst.temp[i] = src.temp[0]; }"),
        "STEP_INDEX_FORM",
    );
    rejected(
        "shadow-i",
        &neg("step src -> dst { let i = 3u64; dst.temp[i] = src.temp[i]; }"),
        "STEP_SHADOW_I",
    );
    rejected(
        "unwritten",
        &neg("step src -> dst { if i == 0u64 { dst.temp[i] = src.temp[i]; } }"),
        "STEP_UNWRITTEN_COLUMN",
    );
    rejected(
        "not-a-field",
        "fn main() -> i32 {\n    let src: Arr[u64, 4] = [1u64, 2u64, 3u64, 4u64];\n    let mut dst: Arr[u64, 4] = [0u64, 0u64, 0u64, 0u64];\n    step src -> dst { dst[0] = src[0]; };\n    42i32\n}\n",
        "STEP_NOT_A_FIELD",
    );
}

#[test]
fn a_constant_bound_on_a_generic_step_is_refused() {
    // D-109 attribution: the trip count is the field's population `N`,
    // so a bound that does not grow with `N` is false for large fields.
    rejected(
        "cost-generic",
        r#"field F[const N: u64] {
    temp: f64,
    edge: Tor,
    nbr: Nbr1,
}
fn diffuse[const N: u64](src: &F[N], dst: F[N]) -> F[N]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  let mut dst = dst;
  step src -> dst {
    dst.temp[i] = src.temp[i - 1] + src.temp[i + 1];
  };
  dst
}
fn main() -> i32 {
    42i32
}
"#,
        "COST_UNBOUNDED",
    );
}
