//! Versions, major-suffix rules and pseudo-versions (SPEC §1.3.2).
//!
//! A version is `vMAJOR.MINOR.PATCH[-prerelease][+build]`. Build metadata is
//! stored but ignored for precedence. A module path admits a major by its
//! suffix: no suffix admits `v0.*` and `v1.*`; `/vN` admits `vN.*` only.

use std::cmp::Ordering;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Semver {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
    pub pre: Vec<String>,
}

fn number(s: &str) -> Option<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0'))
    {
        return None;
    }
    s.parse().ok()
}

impl Semver {
    pub fn parse(v: &str) -> Option<Semver> {
        let rest = v.strip_prefix('v')?;
        let no_build = rest.split('+').next()?;
        let (core, pre) = match no_build.split_once('-') {
            Some((c, p)) => (c, p.split('.').map(str::to_string).collect::<Vec<_>>()),
            None => (no_build, Vec::new()),
        };
        if pre.iter().any(|p| p.is_empty()) {
            return None;
        }
        let mut it = core.split('.');
        let major = number(it.next()?)?;
        let minor = number(it.next()?)?;
        let patch = number(it.next()?)?;
        if it.next().is_some() {
            return None;
        }
        Some(Semver {
            major,
            minor,
            patch,
            pre,
        })
    }

    pub fn is_stable(&self) -> bool {
        self.pre.is_empty()
    }
}

fn cmp_pre_ident(a: &str, b: &str) -> Ordering {
    match (number(a), number(b)) {
        (Some(x), Some(y)) => x.cmp(&y),
        (Some(_), None) => Ordering::Less,
        (None, Some(_)) => Ordering::Greater,
        (None, None) => a.cmp(b),
    }
}

impl Ord for Semver {
    fn cmp(&self, other: &Self) -> Ordering {
        let core =
            (self.major, self.minor, self.patch).cmp(&(other.major, other.minor, other.patch));
        if core != Ordering::Equal {
            return core;
        }
        match (self.pre.is_empty(), other.pre.is_empty()) {
            (true, true) => Ordering::Equal,
            // A release outranks its prereleases.
            (true, false) => Ordering::Greater,
            (false, true) => Ordering::Less,
            (false, false) => {
                for (a, b) in self.pre.iter().zip(other.pre.iter()) {
                    let o = cmp_pre_ident(a, b);
                    if o != Ordering::Equal {
                        return o;
                    }
                }
                self.pre.len().cmp(&other.pre.len())
            }
        }
    }
}

impl PartialOrd for Semver {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `(root, suffix)`: `github.com/acme/verifier/v2` → (`github.com/acme/verifier`, Some(2)).
pub fn split_suffix(module: &str) -> (&str, Option<u64>) {
    if let Some((root, last)) = module.rsplit_once('/') {
        if let Some(n) = last.strip_prefix('v') {
            if let Some(n) = number(n) {
                if n >= 2 {
                    return (root, Some(n));
                }
            }
        }
    }
    (module, None)
}

/// Does `module` admit `version` by its major (§1.3.2)? Returns the expected
/// major on mismatch, for the diagnostic.
pub fn admits(module: &str, version: &str) -> Result<(), String> {
    let Some(sv) = Semver::parse(version) else {
        return Err(format!("`{version}` is not a version"));
    };
    match split_suffix(module).1 {
        Some(n) if sv.major == n => Ok(()),
        Some(n) => Err(format!("`{module}` admits v{n}.*, not `{version}`")),
        None if sv.major <= 1 => Ok(()),
        None => Err(format!(
            "`{module}` (no major suffix) admits v0.* and v1.* only, not `{version}`"
        )),
    }
}

/// The major a module path's pseudo-versions carry (`v<major>.0.0-…`).
pub fn pseudo_major(module: &str) -> u64 {
    split_suffix(module).1.unwrap_or(0)
}

/// `v<major>.0.0-<yyyymmddhhmmss UTC>-<12 hex commit>` (§1.3.2).
pub fn pseudo_version(major: u64, unix_secs: i64, commit: &str) -> String {
    format!("v{major}.0.0-{}-{}", utc_stamp(unix_secs), &commit[..12])
}

/// The 12-hex commit prefix of a pseudo-version, if `version` is one.
pub fn pseudo_prefix(version: &str) -> Option<String> {
    let sv = Semver::parse(version)?;
    let pre = sv.pre.join(".");
    let (stamp, hex) = pre.rsplit_once('-')?;
    let ok_stamp = stamp.len() == 14 && stamp.bytes().all(|b| b.is_ascii_digit());
    let ok_hex = hex.len() == 12 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    if ok_stamp && ok_hex {
        Some(hex.to_string())
    } else {
        None
    }
}

/// `yyyymmddhhmmss` for a Unix timestamp, in UTC (civil-from-days).
pub fn utc_stamp(secs: i64) -> String {
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!(
        "{y:04}{m:02}{d:02}{:02}{:02}{:02}",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precedence_orders_prereleases_below_releases() {
        let v = |s: &str| Semver::parse(s).unwrap();
        assert!(v("v1.4.2") > v("v1.4.1"));
        assert!(v("v1.10.0") > v("v1.9.9"));
        assert!(v("v1.0.0") > v("v1.0.0-rc.2"));
        assert!(v("v1.0.0-rc.10") > v("v1.0.0-rc.2"));
        assert_eq!(v("v1.0.0+a"), v("v1.0.0+b"));
    }

    #[test]
    fn rejects_malformed_versions() {
        for bad in ["1.2.3", "v1.2", "v01.2.3", "v1.2.3.4", "v1.2.3-", "v1.a.0"] {
            assert!(Semver::parse(bad).is_none(), "{bad}");
        }
    }

    #[test]
    fn major_suffix_rules() {
        assert!(admits("github.com/acme/httpie", "v1.4.2").is_ok());
        assert!(admits("github.com/acme/httpie", "v2.0.0").is_err());
        assert!(admits("github.com/acme/verifier/v2", "v2.1.0").is_ok());
        assert!(admits("github.com/acme/verifier/v2", "v1.9.0").is_err());
        assert_eq!(split_suffix("a.b/c/v3"), ("a.b/c", Some(3)));
        assert_eq!(split_suffix("a.b/c/v1"), ("a.b/c/v1", None));
    }

    #[test]
    fn pseudo_versions_round_trip() {
        let commit = "0123abc456def7890123abc456def7890123abc4";
        // 2026-12-24 12:00:00 UTC
        let pv = pseudo_version(2, 1_798_113_600, commit);
        assert_eq!(pv, "v2.0.0-20261224120000-0123abc456de");
        assert_eq!(pseudo_prefix(&pv).as_deref(), Some("0123abc456de"));
        assert!(pseudo_prefix("v1.4.2").is_none());
        assert_eq!(utc_stamp(0), "19700101000000");
    }
}
