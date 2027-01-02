//! `lat mod` against local `file://` git fixtures (SPEC §1.3.14, suite 33).
//!
//! Requests to `https://github.com/…` are redirected to a fixture directory by
//! git's own `url.<base>.insteadOf` configuration (passed through
//! `GIT_CONFIG_COUNT`), so no network is used and no code hook exists.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

struct Sandbox {
    root: PathBuf,
    fx: PathBuf,
    cache: PathBuf,
}

fn sandbox(name: &str) -> Sandbox {
    let root = lattice_tool::scratch::base().join(format!("lat-mod-{name}-{}", std::process::id()));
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
        // The cache is read-only by design; make it writable before removing.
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

/// A fixture repository `github.com/<rel>` (rel like `acme/httpie`).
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

    fn commit(&self, msg: &str) {
        git(&self.0, &["add", "-A"]);
        git(&self.0, &["commit", "-q", "-m", msg, "--allow-empty"]);
    }

    fn tag(&self, name: &str) {
        git(&self.0, &["tag", name]);
    }

    fn annotated_tag(&self, name: &str) {
        git(&self.0, &["tag", "-a", name, "-m", name]);
    }

    fn head(&self) -> String {
        let out = Command::new("git")
            .current_dir(&self.0)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap();
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    }
}

fn module_manifest(
    module: &str,
    version: &str,
    deps: &[(&str, &str)],
    retract: &[(&str, &str)],
) -> String {
    let name = module
        .rsplit('/')
        .find(|s| !s.starts_with('v') || s.len() < 2)
        .unwrap_or("pkg");
    let mut s = format!(
        "[package]\nmodule = \"{module}\"\nname = \"{name}\"\nversion = \"{version}\"\nedition = \"3.0.6\"\nkind = \"lib\"\n\n[dependencies]\n"
    );
    for (p, v) in deps {
        s.push_str(&format!("\"{p}\" = \"{v}\"\n"));
    }
    if !retract.is_empty() {
        s.push_str("\n[retract]\n");
        for (v, why) in retract {
            s.push_str(&format!("\"{v}\" = \"{why}\"\n"));
        }
    }
    s
}

/// A root package with `src/main.lat` importing `imports`.
fn app(sb: &Sandbox, name: &str, imports: &[&str]) -> PathBuf {
    let dir = sb.root.join(name);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        format!(
            "[package]\nmodule = \"github.com/me/{name}\"\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n"
        ),
    )
    .unwrap();
    let mut body = String::new();
    for i in imports {
        body.push_str(&format!("use \"{i}\" as m{};\n", body.len()));
    }
    body.push_str("\npub fn main() -> i64 {\n    0\n}\n");
    std::fs::write(dir.join("src/main.lat"), body).unwrap();
    dir
}

fn lat(sb: &Sandbox, cwd: &Path, args: &[&str]) -> Output {
    let key0 = format!("url.file://{}/.insteadOf", sb.fx.display());
    let cache = sb.cache.to_str().unwrap();
    lattice_tool::driver::with_driver(env!("CARGO_BIN_EXE_lat"), |d| {
        d.run_full(
            args,
            &[
                ("GIT_CONFIG_COUNT", "1"),
                ("GIT_CONFIG_KEY_0", &key0),
                ("GIT_CONFIG_VALUE_0", "https://github.com/"),
                ("LATTICE_CACHE", cache),
            ],
            &["LAT_OFFLINE"],
            Some(cwd),
        )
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

fn lock_text(app: &Path) -> String {
    std::fs::read_to_string(app.join("lat.lock")).unwrap()
}

/// `(path, version, indirect)` for every locked module.
fn locked(app: &Path) -> Vec<(String, String, bool)> {
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(app)).unwrap();
    lock.modules
        .iter()
        .map(|m| (m.path.clone(), m.version.clone(), m.indirect))
        .collect()
}

/// httpie v1.3.0, v1.4.2 (annotated), v1.5.0-rc.1, and a main-branch head.
fn httpie(sb: &Sandbox) -> Repo {
    let r = Repo::new(sb, "acme/httpie");
    r.write("lib.lat", "pub fn get() -> i64 {\n    1\n}\n");
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/httpie", "1.3.0", &[], &[]),
    );
    r.commit("1.3.0");
    r.tag("v1.3.0");
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/httpie", "1.4.2", &[], &[]),
    );
    r.commit("1.4.2");
    r.annotated_tag("v1.4.2");
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/httpie", "1.5.0-rc.1", &[], &[]),
    );
    r.commit("rc");
    r.tag("v1.5.0-rc.1");
    r
}

/// verifier/v2 requires httpie v1.3.0 (a lower bound than the root's).
fn verifier(sb: &Sandbox) -> Repo {
    let r = Repo::new(sb, "acme/verifier");
    r.write("v.lat", "pub fn verify() -> i64 {\n    3\n}\n");
    r.write(
        "lat.toml",
        &module_manifest(
            "github.com/acme/verifier/v2",
            "2.1.0",
            &[("github.com/acme/httpie", "v1.3.0")],
            &[],
        ),
    );
    r.commit("v2.1.0");
    r.tag("v2.1.0");
    r
}

#[test]
fn mvs_keeps_the_maximum_and_marks_the_rest_indirect() {
    let sb = sandbox("mvs");
    httpie(&sb);
    verifier(&sb);
    let a = app(&sb, "app", &["github.com/acme/verifier/v2"]);
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let mut got = locked(&a);
    got.sort();
    // The root does not import httpie, so only verifier is direct; httpie is
    // selected at v1.3.0 because verifier requires it.
    assert_eq!(
        got,
        vec![
            (
                "github.com/acme/httpie".to_string(),
                "v1.3.0".to_string(),
                true
            ),
            (
                "github.com/acme/verifier/v2".to_string(),
                "v2.1.0".to_string(),
                false
            ),
        ]
    );
    // Importing httpie as well selects the maximum requirement, and it is direct.
    let b = app(
        &sb,
        "app2",
        &["github.com/acme/verifier/v2", "github.com/acme/httpie"],
    );
    let o = lat(&sb, &b, &["mod", "add", "github.com/acme/httpie@v1.4.2"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let o = lat(&sb, &b, &["mod", "add", "github.com/acme/verifier/v2"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let httpie_row = locked(&b)
        .into_iter()
        .find(|m| m.0.ends_with("httpie"))
        .unwrap();
    assert_eq!(
        httpie_row,
        ("github.com/acme/httpie".into(), "v1.4.2".into(), false)
    );
}

#[test]
fn major_suffix_admits_its_own_major_only() {
    let sb = sandbox("major");
    httpie(&sb);
    verifier(&sb);
    let a = app(&sb, "app", &[]);
    let o = lat(
        &sb,
        &a,
        &["mod", "add", "github.com/acme/verifier/v2@v1.0.0"],
    );
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("VERSION_MAJOR_MISMATCH"), "{}", text(&o));
    assert!(!a.join("lat.lock").exists());
    let o = lat(
        &sb,
        &a,
        &["mod", "add", "github.com/acme/verifier/v2@v2.1.0"],
    );
    assert_eq!(code(&o), 0, "{}", text(&o));
}

#[test]
fn branch_query_becomes_a_pseudo_version_with_full_commit() {
    let sb = sandbox("pseudo");
    let h = httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    let o = lat(&sb, &a, &["mod", "add", "github.com/acme/httpie@main"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    let m = &lock.modules[0];
    assert!(m.version.starts_with("v0.0.0-"), "{}", m.version);
    let suffix = m.version.rsplit('-').next().unwrap();
    assert_eq!(suffix, &h.head()[..12]);
    assert_eq!(m.commit, h.head());
    assert_eq!(m.commit.len(), 40);
}

#[test]
fn moved_tag_is_a_hash_mismatch_not_a_silent_repin() {
    let sb = sandbox("moved");
    let h = httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    assert_eq!(
        code(&lat(
            &sb,
            &a,
            &["mod", "add", "github.com/acme/httpie@v1.4.2"]
        )),
        0
    );
    let before = lock_text(&a);
    // Move v1.4.2 to a different commit.
    h.write("lib.lat", "pub fn get() -> i64 {\n    9\n}\n");
    h.commit("moved");
    git(&h.0, &["tag", "-f", "-a", "v1.4.2", "-m", "moved", "HEAD"]);
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("HASH_MISMATCH"), "{}", text(&o));
    assert_eq!(lock_text(&a), before, "lock must not change");
}

#[test]
fn stale_manifest_is_rejected_by_check_and_check_never_rewrites() {
    let sb = sandbox("stale");
    httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    // Edit the requirement without tidy.
    let manifest = a.join("lat.toml");
    let edited = std::fs::read_to_string(&manifest).unwrap().replace(
        "\"github.com/acme/httpie\" = \"v1.4.2\"",
        "\"github.com/acme/httpie\" = \"v1.3.0\"",
    );
    std::fs::write(&manifest, &edited).unwrap();
    let lock_before = lock_text(&a);
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("LOCK_STALE"), "{}", text(&o));
    assert_eq!(std::fs::read_to_string(&manifest).unwrap(), edited);
    assert_eq!(lock_text(&a), lock_before);
}

#[test]
fn vendor_round_trips_and_tampering_is_rejected() {
    let sb = sandbox("vendor");
    httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    assert_eq!(code(&lat(&sb, &a, &["mod", "vendor"])), 0);
    let ok = lat(&sb, &a, &["check", "lat.toml", "--mod=vendor"]);
    assert_eq!(code(&ok), 0, "{}", text(&ok));

    let modules = a.join("vendor/modules.txt");
    let good = std::fs::read_to_string(&modules).unwrap();
    std::fs::write(&modules, format!("{good}extra\n")).unwrap();
    let o = lat(&sb, &a, &["check", "lat.toml", "--mod=vendor"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("VENDOR_MISMATCH"), "{}", text(&o));
    std::fs::write(&modules, &good).unwrap();

    let src = a.join("vendor/github.com/acme/httpie/lib.lat");
    std::fs::write(&src, "pub fn get() -> i64 {\n    7\n}\n").unwrap();
    let o = lat(&sb, &a, &["check", "lat.toml", "--mod=vendor"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("VENDOR_MISMATCH"), "{}", text(&o));
}

#[test]
fn missing_cache_is_source_missing_and_download_restores_it() {
    let sb = sandbox("download");
    httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    // Cache entries are read-only (§1.3.8): delete through the tool's own clean path.
    assert_eq!(code(&lat(&sb, &a, &["mod", "clean"])), 0);
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("SOURCE_MISSING"), "{}", text(&o));
    let d = lat(&sb, &a, &["mod", "download"]);
    assert_eq!(code(&d), 0, "{}", text(&d));
    assert_eq!(code(&lat(&sb, &a, &["check", "lat.toml"])), 0);
}

#[test]
fn offline_with_nothing_cached_is_offline_missing() {
    let sb = sandbox("offline");
    httpie(&sb);
    let a = app(&sb, "app", &[]);
    let cache = sb.cache.to_str().unwrap();
    let o = lattice_tool::driver::with_driver(env!("CARGO_BIN_EXE_lat"), |d| {
        d.run(
            &["mod", "add", "github.com/acme/httpie", "--offline"],
            &[("LATTICE_CACHE", cache)],
            Some(&a),
        )
        .into_output()
    });
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("OFFLINE_MISSING"), "{}", text(&o));
}

#[test]
fn symlink_in_the_tree_is_refused_and_nothing_is_installed() {
    let sb = sandbox("symlink");
    let r = httpie(&sb);
    r.write(
        "lat.toml",
        &module_manifest("github.com/acme/httpie", "1.6.0", &[], &[]),
    );
    std::os::unix::fs::symlink("lib.lat", r.0.join("link.lat")).unwrap();
    r.commit("1.6.0 with symlink");
    r.tag("v1.6.0");
    let a = app(&sb, "app", &[]);
    let o = lat(&sb, &a, &["mod", "add", "github.com/acme/httpie@v1.6.0"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("PACKAGE_SYMLINK"), "{}", text(&o));
    assert!(!a.join("lat.lock").exists());
    let installed = sb.cache.join("src/github.com/acme/httpie@v1.6.0");
    assert!(!installed.exists());
}

#[test]
fn retracted_versions_need_an_explicit_add() {
    let sb = sandbox("retract");
    let r = httpie(&sb);
    r.write(
        "lat.toml",
        &module_manifest(
            "github.com/acme/httpie",
            "1.5.0",
            &[],
            &[("v1.4.2", "leaks a secret")],
        ),
    );
    r.commit("1.5.0");
    r.tag("v1.5.0");
    let a = app(&sb, "app", &[]);
    let o = lat(&sb, &a, &["mod", "add", "github.com/acme/httpie@v1.4.2"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("RETRACTED"), "{}", text(&o));
    let o = lat(
        &sb,
        &a,
        &[
            "mod",
            "add",
            "github.com/acme/httpie@v1.4.2",
            "--allow-retracted",
        ],
    );
    assert_eq!(code(&o), 0, "{}", text(&o));
}

#[test]
fn a_broken_manifest_is_e1002_with_exit_1_not_a_panic() {
    let sb = sandbox("broken");
    let a = app(&sb, "app", &[]);
    std::fs::write(a.join("lat.toml"), "[package\nmodule = \n").unwrap();
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("E1002"), "{}", text(&o));
    assert!(!text(&o).contains("panicked"), "{}", text(&o));
}

#[test]
fn an_import_without_a_root_requirement_is_unknown_import() {
    let sb = sandbox("unknown");
    httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("UNKNOWN_IMPORT"), "{}", text(&o));
}

#[test]
fn a_single_file_with_a_string_import_is_unknown_import() {
    let sb = sandbox("single");
    let file = sb.root.join("one.lat");
    std::fs::create_dir_all(&sb.root).unwrap();
    std::fs::write(
        &file,
        "use \"github.com/acme/httpie\" as h;\npub fn main() -> i64 {\n    0\n}\n",
    )
    .unwrap();
    let o = lat(&sb, &sb.root, &["check", "one.lat"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("UNKNOWN_IMPORT"), "{}", text(&o));
}

#[test]
fn tidy_adds_the_missing_module_by_longest_prefix_and_drops_unused() {
    let sb = sandbox("tidy");
    httpie(&sb);
    verifier(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie/client"]);
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let mods = locked(&a);
    assert_eq!(mods.len(), 1);
    assert_eq!(mods[0].0, "github.com/acme/httpie");
    assert_eq!(mods[0].1, "v1.4.2");
    // Remove the import: the requirement is dropped.
    std::fs::write(a.join("src/main.lat"), "pub fn main() -> i64 {\n    0\n}\n").unwrap();
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    assert!(locked(&a).is_empty());
}

#[test]
fn init_refuses_to_overwrite_and_writes_a_checkable_package() {
    let sb = sandbox("init");
    let dir = sb.root.join("newpkg");
    let o = lat(
        &sb,
        &sb.root,
        &[
            "mod",
            "init",
            "newpkg",
            "--module",
            "github.com/me/newpkg",
            "--bin",
        ],
    );
    assert_eq!(code(&o), 0, "{}", text(&o));
    let o = lat(
        &sb,
        &sb.root,
        &["check", dir.join("lat.toml").to_str().unwrap()],
    );
    assert_eq!(code(&o), 0, "{}", text(&o));
    let o = lat(
        &sb,
        &sb.root,
        &["mod", "init", "newpkg", "--module", "github.com/me/newpkg"],
    );
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("MODULE_EXISTS"), "{}", text(&o));
}

#[test]
fn path_dependencies_are_locked_hashed_and_vendored() {
    let sb = sandbox("path-dependency");
    let a = app(&sb, "app", &["local/helper"]);
    let helper = a.join("helper");
    std::fs::create_dir_all(&helper).unwrap();
    std::fs::write(
        helper.join("lat.toml"),
        "[package]\nmodule = \"local/helper\"\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"lib\"\n",
    )
    .unwrap();
    std::fs::write(
        helper.join("lib.lat"),
        "pub fn value() -> i64 {\n    42\n}\n",
    )
    .unwrap();
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"local/helper\" = { path = \"helper\" }\n",
    )
    .unwrap();

    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules.len(), 1);
    let module = &lock.modules[0];
    assert_eq!(module.path, "local/helper");
    assert_eq!(module.origin, "path");
    assert_eq!(module.local_path.as_deref(), Some("helper"));
    assert!(module.tree.starts_with('#'));
    assert_eq!(code(&lat(&sb, &a, &["mod", "verify"])), 0);

    let missing = a.join("helper-missing");
    std::fs::rename(&helper, &missing).unwrap();
    let o = lat(&sb, &a, &["check", "lat.toml"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("SOURCE_MISSING"), "{}", text(&o));
    std::fs::rename(&missing, &helper).unwrap();

    std::fs::write(
        helper.join("lib.lat"),
        "pub fn value() -> i64 {\n    43\n}\n",
    )
    .unwrap();
    let o = lat(&sb, &a, &["mod", "verify"]);
    assert_eq!(code(&o), 1, "{}", text(&o));
    assert!(text(&o).contains("HASH_MISMATCH"), "{}", text(&o));

    // Restore the pinned tree, then prove that vendor mode uses the local
    // sources rather than trying to fetch a module named local/helper.
    std::fs::write(
        helper.join("lib.lat"),
        "pub fn value() -> i64 {\n    42\n}\n",
    )
    .unwrap();
    assert_eq!(code(&lat(&sb, &a, &["mod", "vendor"])), 0);
    assert_eq!(code(&lat(&sb, &a, &["mod", "verify"])), 0);
    assert!(a.join("vendor/local/helper/lib.lat").is_file());
}

#[test]
fn upgrade_preserves_path_requirements_while_upgrading_remotes() {
    let sb = sandbox("upgrade-path");
    httpie(&sb);
    let a = app(&sb, "app", &[]);
    let helper = a.join("helper");
    std::fs::create_dir_all(&helper).unwrap();
    std::fs::write(
        helper.join("lat.toml"),
        "[package]\nmodule = \"local/helper\"\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"lib\"\n",
    )
    .unwrap();
    std::fs::write(
        helper.join("lib.lat"),
        "pub fn value() -> i64 {\n    2\n}\n",
    )
    .unwrap();
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"github.com/acme/httpie\" = \"v1.3.0\"\n\"local/helper\" = { path = \"helper\" }\n",
    )
    .unwrap();

    let o = lat(&sb, &a, &["mod", "upgrade", "--all"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let manifest = lattice_ast::manifest::Manifest::parse(
        &std::fs::read_to_string(a.join("lat.toml")).unwrap(),
    )
    .unwrap();
    let remote = manifest
        .dependencies
        .iter()
        .find(|d| d.0 == "github.com/acme/httpie")
        .unwrap();
    assert_eq!(remote.1, "v1.4.2");
    assert_eq!(remote.2, None);
    let local = manifest
        .dependencies
        .iter()
        .find(|d| d.0 == "local/helper")
        .unwrap();
    assert_eq!(local.2.as_deref(), Some("helper"));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    let local = lock
        .modules
        .iter()
        .find(|m| m.path == "local/helper")
        .unwrap();
    assert_eq!(local.origin, "path");
    assert_eq!(local.local_path.as_deref(), Some("helper"));
}

#[test]
fn root_replace_selects_the_replacement_version() {
    let sb = sandbox("replace-version");
    httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"github.com/acme/httpie\" = \"v1.3.0\"\n\n[replace]\n\"github.com/acme/httpie\" = { module = \"github.com/acme/httpie\", version = \"v1.4.2\" }\n",
    )
    .unwrap();
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules.len(), 1);
    assert_eq!(lock.modules[0].version, "v1.4.2");
    assert_eq!(lock.modules[0].origin, "git");
}

#[test]
fn nested_path_dependencies_resolve_relative_to_their_own_module() {
    let sb = sandbox("nested-path");
    let a = app(&sb, "app", &["local/a"]);
    for (dir, module) in [("a", "local/a"), ("b", "local/b")] {
        std::fs::create_dir_all(a.join(dir)).unwrap();
        let dependencies = if dir == "a" {
            "\n[dependencies]\n\"local/b\" = { path = \"../b\" }\n"
        } else {
            ""
        };
        std::fs::write(
            a.join(dir).join("lat.toml"),
            format!("[package]\nmodule = \"{module}\"\nname = \"{dir}\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"lib\"\n{dependencies}"),
        )
        .unwrap();
        std::fs::write(
            a.join(dir).join("lib.lat"),
            "pub fn value() -> i64 {\n    1\n}\n",
        )
        .unwrap();
    }
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"local/a\" = { path = \"a\" }\n",
    )
    .unwrap();
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules.len(), 2, "{}", lock_text(&a));
    let b = lock.modules.iter().find(|m| m.path == "local/b").unwrap();
    assert_eq!(b.local_path.as_deref(), Some("b"));
    assert_eq!(b.origin, "path");
}

#[test]
fn a_local_replace_does_not_fetch_the_replaced_remote_module() {
    let sb = sandbox("local-replace");
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    let local = a.join("local-httpie");
    std::fs::create_dir_all(&local).unwrap();
    std::fs::write(
        local.join("lat.toml"),
        "[package]\nmodule = \"github.com/acme/httpie\"\nname = \"httpie\"\nversion = \"1.4.2\"\nedition = \"3.0.6\"\nkind = \"lib\"\n",
    )
    .unwrap();
    std::fs::write(local.join("lib.lat"), "pub fn get() -> i64 {\n    7\n}\n").unwrap();
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"github.com/acme/httpie\" = \"v1.3.0\"\n\n[replace]\n\"github.com/acme/httpie\" = { path = \"./local-httpie\" }\n",
    )
    .unwrap();
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules.len(), 1);
    assert_eq!(lock.modules[0].origin, "path");
    assert_eq!(lock.modules[0].local_path.as_deref(), Some("local-httpie"));
    assert_eq!(code(&lat(&sb, &a, &["mod", "verify"])), 0);
}

#[test]
fn changing_git_source_to_a_local_replacement_is_not_a_moved_tag() {
    let sb = sandbox("replace-origin");
    httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    assert_eq!(code(&lat(&sb, &a, &["mod", "tidy"])), 0);
    let local = a.join("local-httpie");
    std::fs::create_dir_all(&local).unwrap();
    std::fs::write(
        local.join("lat.toml"),
        "[package]\nmodule = \"github.com/acme/httpie\"\nname = \"httpie\"\nversion = \"1.4.2\"\nedition = \"3.0.6\"\nkind = \"lib\"\n",
    )
    .unwrap();
    std::fs::write(local.join("lib.lat"), "pub fn get() -> i64 {\n    7\n}\n").unwrap();
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"github.com/acme/httpie\" = \"v1.4.2\"\n\n[replace]\n\"github.com/acme/httpie\" = { path = \"./local-httpie\" }\n",
    )
    .unwrap();
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules[0].origin, "path");
    assert_eq!(lock.modules[0].version, "v1.4.2");
}

#[test]
fn replace_and_dropreplace_update_manifest_and_lock() {
    let sb = sandbox("replace-command");
    httpie(&sb);
    let a = app(&sb, "app", &["github.com/acme/httpie"]);
    let added = lat(&sb, &a, &["mod", "add", "github.com/acme/httpie@v1.3.0"]);
    assert_eq!(code(&added), 0, "{}", text(&added));
    let local = a.join("local-httpie");
    std::fs::create_dir_all(&local).unwrap();
    std::fs::write(
        local.join("lat.toml"),
        "[package]\nmodule = \"github.com/acme/httpie\"\nname = \"httpie\"\nversion = \"1.4.2\"\nedition = \"3.0.6\"\nkind = \"lib\"\n",
    )
    .unwrap();
    let replaced = lat(
        &sb,
        &a,
        &[
            "mod",
            "replace",
            "github.com/acme/httpie",
            "=",
            "./local-httpie",
        ],
    );
    assert_eq!(code(&replaced), 0, "{}", text(&replaced));
    assert!(std::fs::read_to_string(a.join("lat.toml"))
        .unwrap()
        .contains("[replace]"));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules[0].origin, "path");

    let dropped = lat(&sb, &a, &["mod", "dropreplace", "github.com/acme/httpie"]);
    assert_eq!(code(&dropped), 0, "{}", text(&dropped));
    let manifest = lattice_ast::manifest::Manifest::parse(
        &std::fs::read_to_string(a.join("lat.toml")).unwrap(),
    )
    .unwrap();
    assert!(manifest.replace.is_empty());
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules[0].origin, "git");
}

#[test]
fn release_check_validates_version_and_prints_tag_commands() {
    let sb = sandbox("release-check");
    let a = app(&sb, "app", &[]);
    let ok = lat(&sb, &a, &["mod", "release-check", "--version", "0.1.0"]);
    assert_eq!(code(&ok), 0, "{}", text(&ok));
    assert!(text(&ok).contains("git tag v0.1.0"));
    assert!(text(&ok).contains("git push origin v0.1.0"));
    let wrong = lat(&sb, &a, &["mod", "release-check", "--version", "9.9.9"]);
    assert_eq!(code(&wrong), 1, "{}", text(&wrong));
    assert!(text(&wrong).contains("VERSION_MISMATCH"));
}

#[test]
fn root_replace_can_cover_a_path_requirement_from_a_git_module() {
    let sb = sandbox("remote-path-replace");
    let remote = Repo::new(&sb, "acme/remote");
    remote.write(
        "lat.toml",
        "[package]\nmodule = \"github.com/acme/remote\"\nname = \"remote\"\nversion = \"1.0.0\"\nedition = \"3.0.6\"\nkind = \"lib\"\n\n[dependencies]\n\"local/helper\" = { path = \"../helper\" }\n",
    );
    remote.write("lib.lat", "pub fn value() -> i64 {\n    1\n}\n");
    remote.commit("remote");
    remote.tag("v1.0.0");

    let a = app(&sb, "app", &["github.com/acme/remote"]);
    let helper = a.join("helper");
    std::fs::create_dir_all(&helper).unwrap();
    std::fs::write(
        helper.join("lat.toml"),
        "[package]\nmodule = \"local/helper\"\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"lib\"\n",
    )
    .unwrap();
    std::fs::write(
        helper.join("lib.lat"),
        "pub fn value() -> i64 {\n    2\n}\n",
    )
    .unwrap();
    std::fs::write(
        a.join("lat.toml"),
        "[package]\nmodule = \"github.com/me/app\"\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[dependencies]\n\"github.com/acme/remote\" = \"v1.0.0\"\n\n[replace]\n\"local/helper\" = { path = \"./helper\" }\n",
    )
    .unwrap();
    let o = lat(&sb, &a, &["mod", "tidy"]);
    assert_eq!(code(&o), 0, "{}", text(&o));
    let lock = lattice_ast::manifest::Lock::parse(&lock_text(&a)).unwrap();
    assert_eq!(lock.modules.len(), 2, "{}", lock_text(&a));
    let local = lock
        .modules
        .iter()
        .find(|m| m.path == "local/helper")
        .unwrap();
    assert_eq!(local.origin, "path");
    assert_eq!(local.local_path.as_deref(), Some("helper"));
}
