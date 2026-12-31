//! The §12.2 arithmetic modes at the remaining widths (`u8`, `u16` — D-01.6
//! closed the set), `crc32` (§12.1) and `egcd` (§12.1).
//!
//! Every number below is the host-language answer (`u16::wrapping_*` etc.,
//! `binascii.crc32`, the subtraction-walk Bézout coefficients written out in
//! the egcd rows), measured on both executors: the VM runs the program, the
//! native binary is built and run, and the printed lines must be identical.

use std::path::PathBuf;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-numwidths-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Run `src` in the VM, return its stdout.
fn vm(name: &str, src: &str) -> String {
    let path = scratch(name).join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let o = Command::new(BIN)
        .args(["run", "--entry", "main"])
        .arg(&path)
        .output()
        .expect("lat run");
    assert!(
        o.status.success(),
        "vm {name} failed: {}",
        String::from_utf8_lossy(&o.stdout)
    );
    String::from_utf8_lossy(&o.stdout).into_owned()
}

/// Build `src` natively and return the artifact's stdout.
fn native(name: &str, src: &str) -> String {
    let path = scratch(name).join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let bin = scratch(name).join(format!("{name}.native"));
    let build = Command::new(BIN)
        .arg("build")
        .arg(&path)
        .args(["--target", "llvm", "-o"])
        .arg(&bin)
        .output()
        .expect("lat build");
    assert!(
        build.status.success(),
        "native build {name} failed: {}",
        String::from_utf8_lossy(&build.stdout)
    );
    let o = Command::new(&bin).output().expect("run native artifact");
    assert!(o.status.success(), "native {name} failed");
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn both(name: &str, src: &str, expected: &str) {
    let v = vm(name, src);
    let n = native(name, src);
    // The VM prints `main`'s result after the program's own output; the
    // native artifact returns it as the exit code instead.
    assert_eq!(v, format!("{expected}0\n"), "vm {name}");
    assert_eq!(n, expected, "native {name}");
}

const HEADER: &str = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 65536, work <= 65536, mem <= 256)
{
"#;

#[test]
fn u16_modes_match_the_host_answers() {
    let src = format!(
        "use core::numeric::{{wrapping_add_u16, wrapping_sub_u16, wrapping_mul_u16, checked_add_u16, checked_sub_u16, checked_mul_u16, saturating_add_u16, saturating_sub_u16, saturating_mul_u16}};\n\nfn opt(v: Option[u16]) -> u64 {{ match v {{ Some(x) => x as u64, None => 999999u64 }} }}\n\n{HEADER}  let m = 65535u16;\n  println!(\"add {{}} {{}} {{}} {{}} {{}} {{}}\", wrapping_add_u16(0u16, 0u16), wrapping_add_u16(1u16, 2u16), wrapping_add_u16(m, 1u16), wrapping_add_u16(m, m), wrapping_add_u16(m - 1u16, 1u16), wrapping_add_u16(m - 1u16, 2u16));\n  println!(\"sub {{}} {{}} {{}} {{}} {{}} {{}}\", wrapping_sub_u16(0u16, 0u16), wrapping_sub_u16(5u16, 3u16), wrapping_sub_u16(0u16, 1u16), wrapping_sub_u16(m, m), wrapping_sub_u16(3u16, m), wrapping_sub_u16(m, 0u16));\n  println!(\"mul {{}} {{}} {{}} {{}} {{}} {{}} {{}}\", wrapping_mul_u16(0u16, m), wrapping_mul_u16(1u16, m), wrapping_mul_u16(m, m), wrapping_mul_u16(m, 2u16), wrapping_mul_u16(256u16, 256u16), wrapping_mul_u16(1000u16, 1000u16), wrapping_mul_u16(3u16, 4u16));\n  println!(\"cadd {{}} {{}} {{}} {{}}\", opt(checked_add_u16(0u16, 0u16)), opt(checked_add_u16(m, 0u16)), opt(checked_add_u16(m, 1u16)), opt(checked_add_u16(m - 1u16, 1u16)));\n  println!(\"csub {{}} {{}} {{}} {{}}\", opt(checked_sub_u16(5u16, 3u16)), opt(checked_sub_u16(0u16, 0u16)), opt(checked_sub_u16(0u16, 1u16)), opt(checked_sub_u16(m, m)));\n  println!(\"cmul {{}} {{}} {{}} {{}}\", opt(checked_mul_u16(255u16, 255u16)), opt(checked_mul_u16(256u16, 256u16)), opt(checked_mul_u16(0u16, m)), opt(checked_mul_u16(3u16, 4u16)));\n  println!(\"sadd {{}}\", saturating_add_u16(m, 1u16));\n  println!(\"ssub {{}}\", saturating_sub_u16(1u16, 2u16));\n  println!(\"smul {{}}\", saturating_mul_u16(m, 2u16));\n  0\n}}\n"
    );
    both(
        "u16",
        &src,
        "add 0 3 0 65534 65535 0\nsub 0 2 65535 0 4 65535\nmul 0 65535 1 65534 0 16960 12\ncadd 0 65535 999999 65535\ncsub 2 0 999999 0\ncmul 65025 999999 0 12\nsadd 65535\nssub 0\nsmul 65535\n",
    );
}

#[test]
fn u8_modes_match_the_host_answers() {
    let src = format!(
        "use core::numeric::{{wrapping_add_u8, wrapping_sub_u8, wrapping_mul_u8, checked_add_u8, checked_sub_u8, checked_mul_u8, saturating_add_u8, saturating_sub_u8, saturating_mul_u8}};\n\nfn opt(v: Option[u8]) -> u64 {{ match v {{ Some(x) => x as u64, None => 999999u64 }} }}\n\n{HEADER}  let m = 255u8;\n  println!(\"add {{}} {{}} {{}} {{}} {{}}\", wrapping_add_u8(0u8, 0u8), wrapping_add_u8(1u8, 2u8), wrapping_add_u8(m, 1u8), wrapping_add_u8(m, m), wrapping_add_u8(m - 1u8, 1u8));\n  println!(\"sub {{}} {{}} {{}} {{}} {{}}\", wrapping_sub_u8(0u8, 0u8), wrapping_sub_u8(5u8, 3u8), wrapping_sub_u8(0u8, 1u8), wrapping_sub_u8(m, m), wrapping_sub_u8(3u8, m));\n  println!(\"mul {{}} {{}} {{}} {{}} {{}} {{}} {{}}\", wrapping_mul_u8(0u8, m), wrapping_mul_u8(1u8, m), wrapping_mul_u8(m, m), wrapping_mul_u8(m, 2u8), wrapping_mul_u8(16u8, 16u8), wrapping_mul_u8(100u8, 100u8), wrapping_mul_u8(3u8, 4u8));\n  println!(\"cadd {{}} {{}} {{}}\", opt(checked_add_u8(m, 0u8)), opt(checked_add_u8(m, 1u8)), opt(checked_add_u8(m - 1u8, 1u8)));\n  println!(\"csub {{}} {{}}\", opt(checked_sub_u8(0u8, 1u8)), opt(checked_sub_u8(m, m)));\n  println!(\"cmul {{}} {{}} {{}}\", opt(checked_mul_u8(15u8, 17u8)), opt(checked_mul_u8(16u8, 16u8)), opt(checked_mul_u8(0u8, m)));\n  println!(\"sadd {{}}\", saturating_add_u8(m, 1u8));\n  println!(\"ssub {{}}\", saturating_sub_u8(1u8, 2u8));\n  println!(\"smul {{}}\", saturating_mul_u8(m, 2u8));\n  0\n}}\n"
    );
    both(
        "u8",
        &src,
        "add 0 3 0 254 255\nsub 0 2 255 0 4\nmul 0 255 1 254 0 16 12\ncadd 255 999999 255\ncsub 999999 0\ncmul 255 999999 0\nsadd 255\nssub 0\nsmul 255\n",
    );
}

/// `crc32` is the catalogue CRC-32 (check value `0xCBF43926` for
/// `"123456789"`, `891568578` for `"abc"`, `0` for empty), and `egcd`
/// answers the subtraction-walk coefficients, which satisfy
/// `s * x + t * y = g` on every row.
#[test]
fn crc32_and_egcd_match_the_catalogue() {
    let src = format!(
        "use core::hash::crc32;\nuse std::numeric::egcd;\n\n{HEADER}  let digits: Arr[u8, 9] = [49u8, 50u8, 51u8, 52u8, 53u8, 54u8, 55u8, 56u8, 57u8];\n  let abc: Arr[u8, 3] = [97u8, 98u8, 99u8];\n  let empty = &abc[0..0];\n  println!(\"crc {{}} {{}} {{}}\", crc32(&digits[0..9]), crc32(&abc[0..3]), crc32(empty));\n  let (g1, s1, t1) = egcd(30u64, 18u64);\n  println!(\"egcd {{}} {{}} {{}}\", g1, s1, t1);\n  let (g2, s2, t2) = egcd(240u64, 46u64);\n  println!(\"egcd {{}} {{}} {{}}\", g2, s2, t2);\n  let (g3, s3, t3) = egcd(17u64, 5u64);\n  println!(\"egcd {{}} {{}} {{}}\", g3, s3, t3);\n  let (g4, s4, t4) = egcd(1u64, 1u64);\n  println!(\"egcd {{}} {{}} {{}}\", g4, s4, t4);\n  0\n}}\n"
    );
    both(
        "crc_egcd",
        &src,
        "crc 3421780262 891568578 0\negcd 6 2 -3\negcd 2 14 -73\negcd 1 3 -10\negcd 1 1 0\n",
    );
}
