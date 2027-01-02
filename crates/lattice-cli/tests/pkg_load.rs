//! Loading the sources of imported modules (SPEC §1.3.9, §1.3.11): a string
//! import is not only checked against the lock — the package it names is parsed
//! and attached to the program, so `h::call()` is a real call.
//!
//! Fixtures are local `file://` git repositories redirected by git's own
//! `url.<base>.insteadOf` (through `GIT_CONFIG_COUNT`): no network, no code hook.
//! The cache and `vendor/` are the two authorities §1.3.11 names, and both are
//! exercised end to end here. One test pins a hole rather than a rule — see
//! `a_plain_mod_is_still_not_a_visibility_boundary` and `DEVIATIONS.md` D-103.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

struct Sandbox {
    root: PathBuf,
    fx: PathBuf,
    cache: PathBuf,
}

fn sandbox(name: &str) -> Sandbox {
    let root =
        lattice_tool::scratch::base().join(format!("lat-load-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let fx = root.join("github.com");
    std::fs::create_dir_all(&fx).unwrap();
    Sandbox {
        cache: root.join("cache"),
        fx,
        root,
    }
}

impl Drop for Sandbox {
    fn drop(&mut self) {
        let _ = Command::new("chmod")
            .arg("-R")
            .arg("u+w")
            .arg(&self.cache)
            .output();
        let _ = std::fs::remove_dir_all(&self.root);
    }
}

fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .current_dir(dir)
        .args([
            "-c",
            "user.email=t@example.com",
            "-c",
            "user.name=t",
            "-c",
            "tag.gpgsign=false",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

struct Repo(PathBuf);

impl Repo {
    fn new(sb: &Sandbox, rel: &str) -> Repo {
        let dir = sb.fx.join(rel);
        std::fs::create_dir_all(&dir).unwrap();
        git(&dir, &["init", "-q", "-b", "main"]);
        Repo(dir)
    }

    fn write(&self, rel: &str, body: &str) {
        let p = self.0.join(rel);
        if let Some(d) = p.parent() {
            std::fs::create_dir_all(d).unwrap();
        }
        std::fs::write(p, body).unwrap();
    }

    fn commit_tag(&self, msg: &str, tag: &str) {
        git(&self.0, &["add", "-A"]);
        git(&self.0, &["commit", "-q", "-m", msg, "--allow-empty"]);
        git(&self.0, &["tag", tag]);
    }
}

fn module_manifest(module: &str, version: &str, deps: &[(&str, &str)]) -> String {
    let mut s = format!(
        "[package]\nmodule = \"{module}\"\nname = \"{}\"\nversion = \"{version}\"\nedition = \"3.0.6\"\nkind = \"lib\"\n\n[dependencies]\n",
        module.rsplit('/').next().unwrap()
    );
    for (p, v) in deps {
        s.push_str(&format!("\"{p}\" = \"{v}\"\n"));
    }
    s
}

/// A root application whose `src/main.lat` is `body` and whose requirements are
/// exactly the modules its imports name (`tidy` fills the rest).
fn app(sb: &Sandbox, name: &str, body: &str) -> PathBuf {
    let dir = sb.root.join(name);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        format!(
            "[package]\nmodule = \"github.com/me/{name}\"\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n"
        ),
    )
    .unwrap();
    std::fs::write(dir.join("src/main.lat"), body).unwrap();
    dir
}

fn lat(sb: &Sandbox, cwd: &Path, args: &[&str]) -> Output {
    lat_env(sb, cwd, args, &[])
}

fn lat_env(sb: &Sandbox, cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let key0 = format!("url.file://{}/.insteadOf", sb.fx.display());
    let cache = sb.cache.to_str().unwrap();
    let mut all: Vec<(&str, &str)> = vec![
        ("GIT_CONFIG_COUNT", "1"),
        ("GIT_CONFIG_KEY_0", &key0),
        ("GIT_CONFIG_VALUE_0", "https://github.com/"),
        ("LATTICE_CACHE", cache),
    ];
    all.extend_from_slice(env);
    lattice_tool::driver::with_driver(env!("CARGO_BIN_EXE_lat"), |d| {
        d.run_full(args, &all, &["LAT_OFFLINE"], Some(cwd))
            .into_output()
    })
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn code(o: &Output) -> i32 {
    o.status.code().unwrap_or(-1)
}

/// `github.com/acme/httpie` v1.4.2: `get()` calls a private helper, so the
/// module surface is genuinely more than its items.
fn httpie(sb: &Sandbox) -> Repo {
    let r = Repo::new(sb, "acme/httpie");
    r.write(
        "lib.lat",
        "fn base() -> i64 {\n    5\n}\n\npub fn get() -> i64 {\n    base() + 2\n}\n",
    );
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/httpie", "1.4.2", &[]),
    );
    r.commit_tag("1.4.2", "v1.4.2");
    r
}

/// The `pkg/load` case that has nothing to do with git: a path requirement is
/// read from its directory in both build modes (§1.3.6, §1.3.11).
#[test]
fn a_path_dependency_is_loaded_from_its_directory() {
    let sb = sandbox("path");
    let a = app(
        &sb,
        "app",
        "use \"local/helper\" as h;\n\npub fn main() -> i64 {\n    h::value() + 0\n}\n",
    );
    let helper = a.join("helper");
    std::fs::create_dir_all(&helper).unwrap();
    std::fs::write(
        helper.join("lat.toml"),
        "[package]\nmodule = \"local/helper\"\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"lib\"\n",
    )
    .unwrap();
    std::fs::write(
        helper.join("lib.lat"),
        "fn twice(x: i64) -> i64 {\n    x * 2\n}\n\npub fn value() -> i64 {\n    twice(20) + 2\n}\n",
    )
    .unwrap();
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"local/helper\" = { path = \"helper\" }\n",
    )
    .unwrap();

    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "42", "{}", text(&o));
}

#[test]
fn a_cached_dependency_is_compiled_and_runs() {
    let sb = sandbox("cache");
    httpie(&sb);
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie\" as h;\n\npub fn main() -> i64 {\n    h::get() + 1\n}\n",
    );
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));

    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    // 5 + 2 (inside the dependency, through its private helper) + 1.
    assert_eq!(text(&o).trim(), "8", "{}", text(&o));

    // The call is a real call, not a name: the dependency's body is executed.
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
}

#[test]
fn a_vendored_dependency_is_the_authority_under_mod_vendor() {
    let sb = sandbox("vendor");
    httpie(&sb);
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie\" as h;\n\npub fn main() -> i64 {\n    h::get() + 1\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    assert_eq!(code(&lat(&sb, &a, &["mod", "vendor"])), 0);
    // Removing the cache proves the sources come from `vendor/`: the cache is
    // not a fallback in vendor mode (§1.3.11).
    assert_eq!(code(&lat(&sb, &a, &["mod", "clean"])), 0);
    let o = lat_env(
        &sb,
        &a,
        &["run", "--mod=vendor", "lat.toml"],
        &[("LAT_OFFLINE", "1")],
    );
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "8", "{}", text(&o));
    // The cache mode, by contrast, has nothing to read now.
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("SOURCE_MISSING"), "{}", text(&o));
}

#[test]
fn a_package_is_a_directory_and_its_own_import_path() {
    let sb = sandbox("package");
    let r = Repo::new(&sb, "acme/httpie");
    r.write("client/api.lat", "pub fn call() -> i64 {\n    11\n}\n");
    r.write("lib.lat", "pub fn get() -> i64 {\n   7\n}\n");
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/httpie", "1.4.2", &[]),
    );
    r.commit_tag("1.4.2", "v1.4.2");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie/client\" as c;\n\npub fn main() -> i64 {\n    c::call() + 1\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "12", "{}", text(&o));
}

#[test]
fn a_dependency_loads_its_own_dependency() {
    let sb = sandbox("chain");
    httpie(&sb);
    let v = Repo::new(&sb, "acme/verifier");
    v.write(
        "v.lat",
        "use \"github.com/acme/httpie\" as h;\n\npub fn verify() -> i64 {\n    h::get() + 3\n}\n",
    );
    v.write(
        "lat.toml",
        &module_manifest(
            "github.com/acme/verifier",
            "1.1.0",
            &[("github.com/acme/httpie", "v1.4.2")],
        ),
    );
    v.commit_tag("1.1.0", "v1.1.0");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/verifier\" as v;\n\npub fn main() -> i64 {\n    v::verify() + 1\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    // 5 + 2 through httpie, + 3 in verifier, + 1 in the root.
    assert_eq!(text(&o).trim(), "11", "{}", text(&o));
}

#[test]
fn a_missing_package_names_the_directory_it_looked_for() {
    let sb = sandbox("nopackage");
    httpie(&sb);
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie/nope\" as n;\n\npub fn main() -> i64 {\n    0\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("MODULE_NOT_FOUND"), "{}", text(&o));
    assert!(text(&o).contains("no package `nope`"), "{}", text(&o));
}

#[test]
fn an_import_cycle_between_modules_is_a_package_cycle() {
    let sb = sandbox("cycle");
    let a_repo = Repo::new(&sb, "acme/a");
    a_repo.write(
        "a.lat",
        "use \"github.com/acme/b\" as b;\n\npub fn from_a() -> i64 {\n    b::from_b()\n}\n",
    );
    a_repo.write(
        "lat.toml",
        &module_manifest(
            "github.com/acme/a",
            "1.0.0",
            &[("github.com/acme/b", "v1.0.0")],
        ),
    );
    a_repo.commit_tag("1.0.0", "v1.0.0");
    let b_repo = Repo::new(&sb, "acme/b");
    b_repo.write(
        "b.lat",
        "use \"github.com/acme/a\" as a;\n\npub fn from_b() -> i64 {\n    a::from_a()\n}\n",
    );
    b_repo.write(
        "lat.toml",
        &module_manifest(
            "github.com/acme/b",
            "1.0.0",
            &[("github.com/acme/a", "v1.0.0")],
        ),
    );
    b_repo.commit_tag("1.0.0", "v1.0.0");
    let app = app(
        &sb,
        "app",
        "use \"github.com/acme/a\" as a;\n\npub fn main() -> i64 {\n    a::from_a() + 0\n}\n",
    );
    assert_eq!(code(&lat(&sb, &app, &["mod", "tidy"])), 0);
    let o = lat(&sb, &app, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("PACKAGE_CYCLE"), "{}", text(&o));
}

#[test]
fn a_dependency_that_does_not_parse_is_rejected_with_its_file() {
    let sb = sandbox("badparse");
    let r = Repo::new(&sb, "acme/broken");
    r.write("lib.lat", "pub fn get( -> i64 {\n    1\n}\n");
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/broken", "1.0.0", &[]),
    );
    r.commit_tag("1.0.0", "v1.0.0");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/broken\" as b;\n\npub fn main() -> i64 {\n    b::get() + 0\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    // The rejection names the dependency's file, not just "a parse error".
    assert!(text(&o).contains("broken@v1.0.0/lib.lat"), "{}", text(&o));
}

#[test]
fn a_dependency_test_is_not_the_root_s_tests() {
    let sb = sandbox("tests");
    let r = Repo::new(&sb, "acme/httpie");
    r.write(
        "lib.lat",
        "pub fn get() -> i64 {\n    7\n}\n\n#[test]\npub fn dependency_test() -> bool {\n    false\n}\n",
    );
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/httpie", "1.4.2", &[]),
    );
    r.commit_tag("1.4.2", "v1.4.2");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie\" as h;\n\npub fn main() -> i64 {\n    h::get() + 0\n}\n\n#[test]\npub fn root_test() -> bool {\n    h::get() == 7\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["test", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert!(text(&o).contains("root_test"), "{}", text(&o));
    // `tidy` scans root sources only, and so does the test runner: the
    // dependency's `#[test]` (which answers false) must not be executed.
    assert!(!text(&o).contains("dependency_test"), "{}", text(&o));
}

#[test]
fn a_content_import_attaches_the_module_root() {
    let sb = sandbox("content");
    httpie(&sb);
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie\" as h;\n\npub fn main() -> i64 {\n    h::get() + 0\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let lock =
        lattice_ast::manifest::Lock::parse(&std::fs::read_to_string(a.join("lat.lock")).unwrap())
            .unwrap();
    let tree = lock.modules[0].tree.clone();
    assert!(tree.starts_with('#'));
    std::fs::write(
        a.join("src/main.lat"),
        format!("use \"{tree}\" as h;\n\npub fn main() -> i64 {{\n    h::get() + 1\n}}\n"),
    )
    .unwrap();
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "8", "{}", text(&o));
}

#[test]
fn an_import_naming_no_module_is_unknown_import_not_a_panic() {
    let sb = sandbox("unknown");
    httpie(&sb);
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/other\" as o;\n\npub fn main() -> i64 {\n    0\n}\n",
    );
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("UNKNOWN_IMPORT"), "{}", text(&o));
}

#[test]
fn a_dependency_reaches_the_native_backend_too() {
    let sb = sandbox("native");
    httpie(&sb);
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie\" as h;\n\npub fn main() -> i64 {\n    h::get() + 1\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let vm = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&vm), 0, "{}", text(&vm));
    assert_eq!(text(&vm).trim(), "8", "{}", text(&vm));
    // The call lowers to a call of `github.com/acme/httpie::get`, not to a name:
    // the AOT binary answers the same number as the VM, or the native leg is
    // declared absent (no C compiler) rather than counted as agreement.
    let bin = a.join("app.bin");
    let o = lat(
        &sb,
        &a,
        &[
            "build",
            "--target",
            "llvm",
            "lat.toml",
            "-o",
            bin.to_str().unwrap(),
        ],
    );
    if code(&o) != 0 {
        assert!(text(&o).contains("clang"), "{}", text(&o));
        return;
    }
    // The AOT binary answers through its exit status (the entry returns `i64`);
    // `lat test --backend native` reads the same channel.
    let out = Command::new(&bin).output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(8),
        "native said something else: stderr {:?}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A dependency is its `pub` surface (§1.3.1, §3.2). `httpie`'s `base` is
/// private there, and the module is its own crate for the visibility rule, so
/// the root cannot reach it — the function the dependency calls internally stays
/// callable from inside (`a_cached_dependency_is_compiled_and_runs` proves that
/// half).
#[test]
fn a_dependency_s_private_item_is_not_visible() {
    let sb = sandbox("private");
    httpie(&sb);
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/httpie\" as h;\n\npub fn main() -> i64 {\n    h::base() + 100\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("NOT_VISIBLE"), "{}", text(&o));
    assert!(text(&o).contains("h::base"), "{}", text(&o));
}

/// `pub(crate)` in a dependency is visible to the dependency's own modules and
/// to nothing else: the root is a different crate.
#[test]
fn a_dependency_s_crate_visibility_stays_inside_it() {
    let sb = sandbox("pubcrate");
    let r = Repo::new(&sb, "acme/shared");
    r.write(
        "lib.lat",
        "pub(crate) fn half() -> i64 {\n    3\n}\n\npub fn whole() -> i64 {\n    half() * 2\n}\n",
    );
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/shared", "1.0.0", &[]),
    );
    r.commit_tag("1.0.0", "v1.0.0");
    // From inside the dependency the item is fine.
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/shared\" as s;\n\npub fn main() -> i64 {\n    s::whole() + 1\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "7", "{}", text(&o));
    // From the root it is not.
    std::fs::write(
        a.join("src/main.lat"),
        "use \"github.com/acme/shared\" as s;\n\npub fn main() -> i64 {\n    s::half() + 100\n}\n",
    )
    .unwrap();
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("NOT_VISIBLE"), "{}", text(&o));
}

/// Inside the package, `pub(crate)`/`pub(mod)` are its own business: a nested
/// module of a dependency calling a `pub(crate)` item of its sibling is not a
/// boundary crossing, and the pass must not read it as one.
#[test]
fn a_dependency_s_own_modules_keep_their_pub_crate_access() {
    let sb = sandbox("pubcrate-inner");
    let r = Repo::new(&sb, "acme/nested");
    r.write(
        "lib.lat",
        "mod inner {\n    pub(crate) fn half() -> i64 {\n        3\n    }\n}\n\npub fn whole() -> i64 {\n    inner::half() * 2\n}\n",
    );
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/nested", "1.0.0", &[]),
    );
    r.commit_tag("1.0.0", "v1.0.0");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/nested\" as n;\n\npub fn main() -> i64 {\n    n::whole() + 1\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "7", "{}", text(&o));
}

/// The package rule is enforced; the `mod` rule of the same section is not
/// (`DEVIATIONS.md` D-103: it needs a crate identity, not the first path
/// segment). This test pins the second half so that closing it is visible.
#[test]
fn a_plain_mod_is_still_not_a_visibility_boundary() {
    let sb = sandbox("modhole");
    let dir = sb.root.join("plain");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("geo.lat"),
        "fn hidden(x: i64) -> i64 {\n    x * 2\n}\n\npub fn area(x: i64) -> i64 {\n    hidden(x)\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("main.lat"),
        "mod geo;\n\npub fn main() -> i64 {\n    geo::hidden(3) + 100\n}\n",
    )
    .unwrap();
    let o = lat(&sb, &dir, &["run", "main.lat"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "106", "{}", text(&o));
}

/// A type of the dependency is named by `h::T` exactly like a function is: a
/// private struct cannot appear in a root signature, and cannot be built.
#[test]
fn a_dependency_s_private_type_is_not_nameable() {
    let sb = sandbox("private-type");
    let r = Repo::new(&sb, "acme/hid");
    r.write(
        "lib.lat",
        "struct Hidden { x: i64 }\n\npub fn make() -> Hidden {\n    Hidden { x: 7 }\n}\n",
    );
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/hid", "1.0.0", &[]),
    );
    r.commit_tag("1.0.0", "v1.0.0");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/hid\" as h;\n\nfn take(x: h::Hidden) -> i64 {\n    2\n}\n\npub fn main() -> i64 {\n    take(h::make()) + 100\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("NOT_VISIBLE"), "{}", text(&o));
    assert!(text(&o).contains("h::Hidden"), "{}", text(&o));
}

/// `h::Hidden { x: 1 }` — the constructor names the type too.
#[test]
fn a_dependency_s_private_struct_cannot_be_constructed() {
    let sb = sandbox("private-lit");
    let r = Repo::new(&sb, "acme/hid");
    r.write(
        "lib.lat",
        "struct Hidden { x: i64 }\n\npub fn make() -> i64 {\n    7\n}\n",
    );
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/hid", "1.0.0", &[]),
    );
    r.commit_tag("1.0.0", "v1.0.0");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/hid\" as h;\n\npub fn main() -> i64 {\n    let _h = h::Hidden { x: 1 };\n    h::make()\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("NOT_VISIBLE"), "{}", text(&o));
}

/// **A residue, pinned.** §3.2 makes a struct field private by default, but the
/// name tree carries items, not fields, and `o.y` needs the type of `o` to be
/// resolved to a struct — that is the type checker's job, not this pass's. So a
/// private field of a `pub` struct in a dependency is still writable and
/// readable from the root. D-103 names it; the day it is closed this test flips.
#[test]
fn a_dependency_s_private_field_is_still_writable() {
    let sb = sandbox("private-field");
    let r = Repo::new(&sb, "acme/field");
    r.write(
        "lib.lat",
        "pub struct Open { pub x: i64, y: i64 }\n\npub fn make() -> Open {\n    Open { x: 1, y: 2 }\n}\n",
    );
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/field", "1.0.0", &[]),
    );
    r.commit_tag("1.0.0", "v1.0.0");
    let a = app(
        &sb,
        "app",
        "use \"github.com/acme/field\" as f;\n\npub fn main() -> i64 {\n    let o = f::Open { x: 10, y: 20 };\n    o.x + o.y\n}\n",
    );
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let o = lat(&sb, &a, &["run", "lat.toml"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    assert_eq!(text(&o).trim(), "30", "{}", text(&o));
}
