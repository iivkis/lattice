//! The `--serve` test daemon: a long-lived `lat` that executes framed
//! requests in-process, so a test harness pays process startup and the
//! stdlib parse once per suite instead of once per case.
//!
//! Protocol (line-framed requests on stdin, counted responses on the
//! saved stdout): `REQ <argc> <envc> <has_cwd> <has_key>`, then argc argv
//! lines, envc `K=V` lines, and the optional cwd/key lines. Each reply
//! is `RESP <code> <outlen> <errlen>` followed by the two byte blocks.
//! The executor callback runs one request (the CLI installs its own
//! output capture there and returns what it captured); this module owns
//! everything process-shaped around it — fd 0 to `/dev/null` (a program
//! must never eat the protocol), fd 1/2 to pipes (a program's own output
//! bypasses the CLI's capture macros), and per-request env/cwd,
//! restored afterwards. Requests are serialized on this thread, which
//! is what makes the fd swaps race-free. This crate is already a
//! declared `unsafe` exception (audit.rs); the fd juggling below is the
//! whole of it, and every other line is safe Rust.

use std::io::{BufRead, BufReader, Read, Write};

/// Run the daemon loop until the request stream closes. `exec` runs one
/// request and returns `(exit code, captured stdout, captured stderr)`;
/// whatever the executed program itself wrote to fd 1/2 is prepended to
/// the matching stream (program output precedes the CLI's own result
/// print, which is the order a subprocess invocation produces).
#[cfg(unix)]
pub fn run_daemon<F>(exec: F) -> i32
where
    F: Fn(&[String], Option<String>) -> (i32, Vec<u8>, Vec<u8>),
{
    use std::os::unix::io::{AsRawFd, FromRawFd};
    extern "C" {
        fn dup(oldfd: i32) -> i32;
        fn dup2(oldfd: i32, newfd: i32) -> i32;
        fn pipe(fds: *mut i32) -> i32;
        fn close(fd: i32) -> i32;
    }
    let saved_in = unsafe { dup(0) };
    let saved_out = unsafe { dup(1) };
    let saved_err = unsafe { dup(2) };
    let mut proto_out = unsafe { std::fs::File::from_raw_fd(dup(saved_out)) };
    let mut lines = BufReader::new(std::io::stdin());
    let mut first_line = String::new();
    loop {
        first_line.clear();
        if lines.read_line(&mut first_line).unwrap_or(0) == 0 {
            break;
        }
        let header = first_line.trim_end().to_string();
        let nums: Vec<i64> = header
            .split_whitespace()
            .skip(1)
            .filter_map(|w| w.parse().ok())
            .collect();
        if !header.starts_with("REQ") || nums.len() < 4 {
            break;
        }
        let (argc, envc, has_cwd, has_key) =
            (nums[0] as usize, nums[1] as usize, nums[2], nums[3]);
        let mut argv: Vec<String> = Vec::with_capacity(argc);
        let mut broken = false;
        for _ in 0..argc {
            let mut line = String::new();
            if lines.read_line(&mut line).unwrap_or(0) == 0 {
                broken = true;
                break;
            }
            argv.push(line.trim_end_matches('\n').to_string());
        }
        if broken {
            break;
        }
        // Env lines may also be removals: `!KEY` unsets KEY for this
        // request (the test Sandboxes use it for LAT_OFFLINE).
        let mut env: Vec<(String, Option<String>)> = Vec::with_capacity(envc);
        for _ in 0..envc {
            let mut line = String::new();
            if lines.read_line(&mut line).unwrap_or(0) == 0 {
                broken = true;
                break;
            }
            let line = line.trim_end_matches('\n');
            if let Some(k) = line.strip_prefix('!') {
                env.push((k.to_string(), None));
            } else if let Some((k, v)) = line.split_once('=') {
                env.push((k.to_string(), Some(v.to_string())));
            }
        }
        if broken {
            break;
        }
        let take_line = |lines: &mut BufReader<std::io::Stdin>| -> String {
            let mut line = String::new();
            let _ = lines.read_line(&mut line);
            line.trim_end_matches('\n').to_string()
        };
        let cwd = if has_cwd == 1 {
            Some(take_line(&mut lines))
        } else {
            None
        };
        let cache_key = if has_key == 1 {
            let k = take_line(&mut lines);
            if k.is_empty() { None } else { Some(k) }
        } else {
            None
        };
        let mut saved_env: Vec<(String, Option<std::ffi::OsString>)> = Vec::new();
        for (k, v) in &env {
            saved_env.push((k.clone(), std::env::var_os(k)));
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
        let saved_cwd = std::env::current_dir().ok();
        if let Some(dir) = &cwd {
            let _ = std::env::set_current_dir(dir);
        }
        let devnull = std::fs::File::open("/dev/null").ok();
        let mut pipefds = [0i32; 2];
        let mut out_r = -1;
        let mut err_r = -1;
        unsafe {
            if let Some(f) = &devnull {
                dup2(f.as_raw_fd(), 0);
            }
            if pipe(pipefds.as_mut_ptr()) == 0 {
                out_r = pipefds[0];
                dup2(pipefds[1], 1);
                close(pipefds[1]);
            }
            if pipe(pipefds.as_mut_ptr()) == 0 {
                err_r = pipefds[0];
                dup2(pipefds[1], 2);
                close(pipefds[1]);
            }
        }
        let (code, cap_out, cap_err) = exec(&argv, cache_key);
        unsafe {
            dup2(saved_in, 0);
            dup2(saved_out, 1);
            dup2(saved_err, 2);
        }
        let drain = |fd: i32| -> Vec<u8> {
            if fd < 0 {
                return Vec::new();
            }
            let mut f = unsafe { std::fs::File::from_raw_fd(fd) };
            let mut bytes = Vec::new();
            let _ = f.read_to_end(&mut bytes);
            bytes
        };
        let mut out = drain(out_r);
        out.extend_from_slice(&cap_out);
        let mut err = drain(err_r);
        err.extend_from_slice(&cap_err);
        for (k, old) in saved_env {
            match old {
                Some(v) => std::env::set_var(&k, v),
                None => std::env::remove_var(&k),
            }
        }
        if let Some(dir) = saved_cwd {
            let _ = std::env::set_current_dir(dir);
        }
        let header = format!("RESP {code} {} {}\n", out.len(), err.len());
        if proto_out.write_all(header.as_bytes()).is_err()
            || proto_out.write_all(&out).is_err()
            || proto_out.write_all(&err).is_err()
            || proto_out.flush().is_err()
        {
            break;
        }
    }
    0
}

/// The daemon is a unix test harness; elsewhere it simply does not run
/// (a client that cannot spawn it falls back to subprocesses).
#[cfg(not(unix))]
pub fn run_daemon<F>(_exec: F) -> i32
where
    F: Fn(&[String], Option<String>) -> (i32, Vec<u8>, Vec<u8>),
{
    3
}
