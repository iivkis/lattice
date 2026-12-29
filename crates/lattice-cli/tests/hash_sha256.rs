//! `core::hash::sha256` — the §12.1 algorithm that needs rotations, a message
//! schedule and padding (DEVIATIONS D-01.6, D-111).
//!
//! The answers are `hashlib.sha256`'s, so a wrong rotation amount, a wrong round
//! constant or a wrong length word shows up as a different number rather than as
//! a passing `lat check`. Each vector is its own program with one `sha256_word`
//! call per function: within one program a returned array read *after* another
//! call can still be the wrong value (D-117), and a test that trips that would
//! say "SHA-256 is wrong" when the arithmetic is right.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-sha256-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn run_vector(name: &str, src: &str, expected: &str) {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    let stdout = String::from_utf8_lossy(&o.stdout);
    let mut words: Vec<&str> = stdout.lines().take(8).collect();
    assert_eq!(words.len(), 8, "{t}");
    words.sort();
    let mut want: Vec<&str> = expected.split(' ').collect();
    want.sort();
    assert_eq!(words, want, "{t}");
}

/// the empty input is one block of padding and the length zero; the digest is
/// the published e3b0c442…f4c0b943.
#[test]
fn sha256_of_the_empty_input() {
    let src = r#"use core::hash::sha256_word;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  println!("{}", w0(cap));
  println!("{}", w1(cap));
  println!("{}", w2(cap));
  println!("{}", w3(cap));
  println!("{}", w4(cap));
  println!("{}", w5(cap));
  println!("{}", w6(cap));
  println!("{}", w7(cap));
  0
}

fn w0(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 0u64)
}

fn w1(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 1u64)
}

fn w2(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 2u64)
}

fn w3(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 3u64)
}

fn w4(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 4u64)
}

fn w5(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 5u64)
}

fn w6(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 6u64)
}

fn w7(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 1] = [0u8];
  sha256_word(&m[0..0], 7u64)
}
"#;
    run_vector(
        "sha256_of_the_empty_input",
        src,
        "3820012610 2566659092 2600203464 2574235940 665731556 1687917388 2761267483 2018687061",
    );
}

/// the published ba7816bf…f20015ad vector.
#[test]
fn sha256_of_abc() {
    let src = r#"use core::hash::sha256_word;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  println!("{}", w0(cap));
  println!("{}", w1(cap));
  println!("{}", w2(cap));
  println!("{}", w3(cap));
  println!("{}", w4(cap));
  println!("{}", w5(cap));
  println!("{}", w6(cap));
  println!("{}", w7(cap));
  0
}

fn w0(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 0u64)
}

fn w1(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 1u64)
}

fn w2(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 2u64)
}

fn w3(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 3u64)
}

fn w4(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 4u64)
}

fn w5(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 5u64)
}

fn w6(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 6u64)
}

fn w7(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  sha256_word(&m[0..3], 7u64)
}
"#;
    run_vector(
        "sha256_of_abc",
        src,
        "3128432319 2399260650 1094795486 1571693091 2953011619 2518121116 3021012833 4060091821",
    );
}

/// one byte short of the length that needs a second block: the `0x80` and the
/// length both fit, so this says the padding branch is chosen by the block index and not
/// the message length.
#[test]
fn sha256_of_a_55_byte_message() {
    let src = r#"use core::hash::sha256_word;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  println!("{}", w0(cap));
  println!("{}", w1(cap));
  println!("{}", w2(cap));
  println!("{}", w3(cap));
  println!("{}", w4(cap));
  println!("{}", w5(cap));
  println!("{}", w6(cap));
  println!("{}", w7(cap));
  0
}

fn w0(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 0u64)
}

fn w1(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 1u64)
}

fn w2(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 2u64)
}

fn w3(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 3u64)
}

fn w4(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 4u64)
}

fn w5(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 5u64)
}

fn w6(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 6u64)
}

fn w7(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 55] = [97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8, 97u8];
  sha256_word(&m[0..55], 7u64)
}
"#;
    run_vector(
        "sha256_of_a_55_byte_message",
        src,
        "2672005368 3540790745 784986261 3059624858 3920668965 2770701860 480190097 259212056",
    );
}

/// one byte past it: the message needs two blocks, so the outer loop runs twice
/// and `h` has to carry the state across them.
#[test]
fn sha256_of_a_56_byte_message() {
    let src = r#"use core::hash::sha256_word;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  println!("{}", w0(cap));
  println!("{}", w1(cap));
  println!("{}", w2(cap));
  println!("{}", w3(cap));
  println!("{}", w4(cap));
  println!("{}", w5(cap));
  println!("{}", w6(cap));
  println!("{}", w7(cap));
  0
}

fn w0(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 0u64)
}

fn w1(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 1u64)
}

fn w2(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 2u64)
}

fn w3(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 3u64)
}

fn w4(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 4u64)
}

fn w5(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 5u64)
}

fn w6(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 6u64)
}

fn w7(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 56] = [98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8, 98u8];
  sha256_word(&m[0..56], 7u64)
}
"#;
    run_vector(
        "sha256_of_a_56_byte_message",
        src,
        "2784783904 978070373 2098009400 2241012756 3003106985 1057983480 3004707605 3852935468",
    );
}

/// exactly one block of data plus its padding block.
#[test]
fn sha256_of_a_64_byte_message() {
    let src = r#"use core::hash::sha256_word;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  println!("{}", w0(cap));
  println!("{}", w1(cap));
  println!("{}", w2(cap));
  println!("{}", w3(cap));
  println!("{}", w4(cap));
  println!("{}", w5(cap));
  println!("{}", w6(cap));
  println!("{}", w7(cap));
  0
}

fn w0(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 0u64)
}

fn w1(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 1u64)
}

fn w2(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 2u64)
}

fn w3(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 3u64)
}

fn w4(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 4u64)
}

fn w5(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 5u64)
}

fn w6(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 6u64)
}

fn w7(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 64] = [100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8, 100u8];
  sha256_word(&m[0..64], 7u64)
}
"#;
    run_vector(
        "sha256_of_a_64_byte_message",
        src,
        "3641910181 697252767 2169352862 4204950002 1337838829 4258292297 462077070 129497961",
    );
}

/// two data blocks and a padding block, i.e. the schedule extension runs for
/// every block and the second block's words come from the message and not from zeros.
#[test]
fn sha256_of_a_119_byte_message() {
    let src = r#"use core::hash::sha256_word;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  println!("{}", w0(cap));
  println!("{}", w1(cap));
  println!("{}", w2(cap));
  println!("{}", w3(cap));
  println!("{}", w4(cap));
  println!("{}", w5(cap));
  println!("{}", w6(cap));
  println!("{}", w7(cap));
  0
}

fn w0(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 0u64)
}

fn w1(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 1u64)
}

fn w2(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 2u64)
}

fn w3(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 3u64)
}

fn w4(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 4u64)
}

fn w5(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 5u64)
}

fn w6(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 6u64)
}

fn w7(cap: &Cap[stdio]) -> u32
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 119] = [99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8, 99u8];
  sha256_word(&m[0..119], 7u64)
}
"#;
    run_vector(
        "sha256_of_a_119_byte_message",
        src,
        "1546686919 2214034302 2764522767 4066046733 4216867002 4274746604 1376813633 4279504911",
    );
}

/// The same digest in both executors: `lat test --backend both` runs the
/// function in the interpreter and in the JIT, and the two have to agree with
/// each other *and* with `hashlib` (the first word of the `"abc"` digest).
#[test]
fn the_two_executors_agree_on_the_first_word_of_abc() {
    let p = scratch(
        "both",
        r#"use core::hash::sha256_word;

#[test]
fn abc_first_word(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let abc: Arr[u8, 3] = [97u8, 98u8, 99u8];
  let w = sha256_word(&abc[0..3], 0u64);
  w == 3128432319u32
}
"#,
    );
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("1 passed"), "{t}");
}
