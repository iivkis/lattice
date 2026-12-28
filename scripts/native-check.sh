#!/usr/bin/env bash
# What the *host toolchain* can and cannot do for this repository.
#
# The Rust workspace needs nothing but cargo. The native backends (§11.2) need a
# C/LLVM compiler, and the differential VM=LLVM check (D-11) needs to be able to
# run the result. This script states both, per compiler, instead of assuming.
#
#   scripts/native-check.sh            # report and exit 0 if nothing claimed failed
#   LAT=target/debug/lat scripts/native-check.sh
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
LAT=${LAT:-$root/target/debug/lat}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

fail=0
say() { printf '%-28s %s\n' "$1" "$2"; }

if [ ! -x "$LAT" ]; then
    say "lat" "MISSING — build it first: cargo build -p lattice-cli"
    exit 2
fi

# A *clang* driver is what compiles LLVM IR; `zig cc` is one too, which is how a
# machine without a package manager can still get there. Plain gcc is not: it
# treats a `.ll` file as a linker input, ignores it, and exits 0 — so it is
# reported as absent rather than mistaken for a working path.
CC=""
for c in clang "zig cc"; do
    if command -v ${c%% *} >/dev/null 2>&1; then CC=$c; break; fi
done
say "IR compiler" "${CC:-MISSING (clang or zig cc needed for native targets)}"
llvm_as="${LLVM_AS:-$(command -v llvm-as || true)}"
say "llvm-as" "${llvm_as:-MISSING (optional: text IR is verified in-process)}"

# 1. A single region: IR must be emitted and structural verification must pass.
if "$LAT" build "$root/scripts/smoke.lat" --target llvm-ir -o "$tmp/smoke.ll" >/dev/null 2>&1; then
    say "emit IR (single region)" "ok"
    if [ -n "$CC" ]; then
        if $CC -Wno-override-module -c "$tmp/smoke.ll" -o "$tmp/smoke.o" >"$tmp/cc.log" 2>&1 \
            && [ -s "$tmp/smoke.o" ]; then
            say "compile IR ($CC)" "ok"
        else
            say "compile IR ($CC)" "FAILED — see $tmp/cc.log"
            fail=1
        fi
    else
        say "compile IR" "skipped (no compiler)"
    fi
else
    say "emit IR (single region)" "FAILED"
    fail=1
fi

# 2. Branches and loops: region parameters become `phi`s over the real incoming
#    edges, and a loop's back edge is a forward reference — legal SSA, and a
#    structural check that assumed "defined earlier in the text" used to reject
#    it. Both now build, so a regression here is a regression.
if "$LAT" build "$root/scripts/branchy.lat" --target llvm-ir -o "$tmp/branchy.ll" >"$tmp/br.log" 2>&1; then
    say "emit IR (two regions)" "ok"
else
    say "emit IR (two regions)" "FAILED — see $tmp/br.log"
    fail=1
fi
if "$LAT" build "$root/scripts/loopy.lat" --target llvm -o "$tmp/loopy" >"$tmp/loop.log" 2>&1; then
    say "emit IR (loop)" "ok"
else
    say "emit IR (loop)" "FAILED — see $tmp/loop.log"
    fail=1
fi

# 3. Native executable: this needs `clang` on PATH by name, because the backend
#    probes for it (§11.2 toolchain detection). Rejects are reported, not hidden.
if command -v clang >/dev/null 2>&1; then
    if "$LAT" build "$root/scripts/smoke.lat" --target llvm -o "$tmp/exe" >"$tmp/exe.log" 2>&1; then
        "$tmp/exe" 3 4 >/dev/null 2>&1
        native_status=$?
        if [ "$native_status" -eq 7 ]; then
            say "native exe (clang)" "ok — add(3, 4) => 7"
        else
            say "native exe (clang)" "FAILED — add(3, 4) exit=$native_status"
            fail=1
        fi
    else
        say "native exe (clang)" "FAILED — see $tmp/exe.log"
        fail=1
    fi
else
    say "native exe (clang)" "skipped (clang not on PATH)"
fi

# 3b. The executable shim must pass process arguments and propagate the entry
#     result, rather than calling every entry with zeroes. The OS exposes the
#     low eight bits of the C `int` result as the process exit status.
if command -v clang >/dev/null 2>&1; then
    cat > "$tmp/native-args.lat" <<'LAT'
pub fn main(a: u64, b: u64) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a + b
}
LAT
    if "$LAT" build "$tmp/native-args.lat" --target llvm -o "$tmp/native-args" >"$tmp/native-args-build.log" 2>&1; then
        "$tmp/native-args" 20 22 >/dev/null 2>&1
        args_status=$?
        "$tmp/native-args" 20 >/dev/null 2>&1
        missing_status=$?
        if [ "$args_status" -eq 42 ] && [ "$missing_status" -eq 2 ]; then
            say "native entry ABI" "ok — 20 + 22 => 42; missing argument => 2"
        else
            say "native entry ABI" "FAILED — result=$args_status, missing=$missing_status"
            fail=1
        fi
    else
        say "native entry ABI" "FAILED — see $tmp/native-args-build.log"
        fail=1
    fi
fi

# 4. VM ≡ LLVM for a single-region function (§11.4, D-11): compile the emitted
#    code, call it from C, and compare against the VM's own answer. This is a
#    slice of the conformance claim, not the claim.
vm=$("$LAT" run "$root/scripts/smoke.lat" --entry add --arg 3 --arg 4 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/smoke.lat" --target c-lib -o "$tmp/libsmoke.a" >"$tmp/c-lib.log" 2>&1; then
    say "vm == llvm ($CC)" "FAILED — c-lib build; see $tmp/c-lib.log"
    fail=1
else
    cat > "$tmp/harness.c" <<'C'
#include <stdio.h>
extern long lat_add(long, long);
int main(void) { printf("%ld\n", lat_add(3, 4)); return 0; }
C
    if ! ar t "$tmp/libsmoke.a" >"$tmp/ar.log" 2>&1 || [ ! -s "$tmp/ar.log" ]; then
        say "c-lib archive" "FAILED — ar could not read the artifact; see $tmp/ar.log"
        fail=1
    elif ! $CC -O1 "$tmp/harness.c" "$tmp/libsmoke.a" -o "$tmp/harness" >"$tmp/h.log" 2>&1; then
        say "vm == llvm ($CC)" "FAILED — C link; see $tmp/h.log"
        fail=1
    elif [ "$("$tmp/harness")" = "$vm" ]; then
        say "vm == llvm ($CC)" "ok ($vm; archive verified)"
    else
        say "vm == llvm ($CC)" "MISMATCH — vm=$vm"
        fail=1
    fi
fi

# 4b. Derived `Clone`/`Eq`/`Ord` at a closed scalar instance (§12.2): the
#     instance carries the operation itself (a value copy, a comparison and the
#     `Ordering` diamond) instead of a `u64::clone` symbol that does not exist.
#     A VM-only answer would hide a broken instruction here, so both backends
#     are run and compared.
derive_vm=$("$LAT" run "$root/scripts/derive_generic.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (derive)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/derive_generic.lat" --target llvm -o "$tmp/derive" >"$tmp/derive.log" 2>&1; then
    say "vm == llvm (derive)" "FAILED — see $tmp/derive.log"
    fail=1
else
    "$tmp/derive" >/dev/null 2>&1
    derive_native=$?
    if [ -z "$derive_vm" ]; then
        say "vm == llvm (derive)" "FAILED — the VM rejected the instance"
        fail=1
    elif [ "$derive_native" -eq "$derive_vm" ]; then
        say "vm == llvm (derive)" "ok ($derive_vm)"
    else
        say "vm == llvm (derive)" "MISMATCH — vm=$derive_vm native=$derive_native"
        fail=1
    fi
fi

# 4c. Loop and branch state (D-64): an `if` that assigns a local, a `while`
#     accumulator and a `for` accumulator over both. Both backends must agree,
#     because a carried value that never reaches the join or the back edge shows
#     up as a stale accumulator *and* as a different exit status.
loop_vm=$("$LAT" run "$root/scripts/loop_state.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (loop state)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/loop_state.lat" --target llvm -o "$tmp/loop_state" >"$tmp/loop_state.log" 2>&1; then
    say "vm == llvm (loop state)" "FAILED — see $tmp/loop_state.log"
    fail=1
else
    "$tmp/loop_state" >/dev/null 2>&1
    loop_native=$?
    if [ -z "$loop_vm" ]; then
        say "vm == llvm (loop state)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$loop_native" -eq "$loop_vm" ]; then
        say "vm == llvm (loop state)" "ok ($loop_vm from both)"
    else
        say "vm == llvm (loop state)" "MISMATCH — vm=$loop_vm native=$loop_native"
        fail=1
    fi
fi

# 4c2. Derived bodies (D-73): two functions whose bodies are terms the contracts
#      define, called from `main`. Nothing about the backends should differ —
#      the body is in the surface before typing — so a mismatch would mean the
#      replacement happened somewhere later than it claims to.
derived_vm=$("$LAT" run "$root/scripts/derived_body.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (derived body)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/derived_body.lat" --target llvm -o "$tmp/derived_body" >"$tmp/derived.log" 2>&1; then
    say "vm == llvm (derived body)" "FAILED — see $tmp/derived.log"
    fail=1
else
    "$tmp/derived_body" >/dev/null 2>&1
    derived_native=$?
    if [ -z "$derived_vm" ]; then
        say "vm == llvm (derived body)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$derived_native" -eq "$derived_vm" ]; then
        say "vm == llvm (derived body)" "ok ($derived_vm from both)"
    else
        say "vm == llvm (derived body)" "MISMATCH — vm=$derived_vm native=$derived_native"
        fail=1
    fi
fi

# 4d. String literals (D-65): a literal is a module-level object with the
#     allocation header `len` reads, so byte lengths must agree across backends.
#     Before this the emitter wrote `add ptr 0, 0` and clang refused the module.
string_vm=$("$LAT" run "$root/scripts/strings.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (string)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/strings.lat" --target llvm -o "$tmp/strings" >"$tmp/strings.log" 2>&1; then
    say "vm == llvm (string)" "FAILED — see $tmp/strings.log"
    fail=1
else
    "$tmp/strings" >/dev/null 2>&1
    string_native=$?
    if [ -z "$string_vm" ]; then
        say "vm == llvm (string)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$string_native" -eq "$string_vm" ]; then
        say "vm == llvm (string)" "ok ($string_vm from both)"
    else
        say "vm == llvm (string)" "MISMATCH — vm=$string_vm native=$string_native"
        fail=1
    fi
fi

# 4e. Owned `String` (§12.2): the object has a stable address, the bytes are a
#     separate allocation that growth replaces. Appending in a loop, copying
#     through `as_str`, `&mut String` parameters, `clear`, `is_empty` and `free`
#     must agree across the two executors.
strbuf_vm=$("$LAT" run "$root/scripts/strbuf.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (string buffer)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/strbuf.lat" --target llvm -o "$tmp/strbuf" >"$tmp/strbuf.log" 2>&1; then
    say "vm == llvm (string buffer)" "FAILED — see $tmp/strbuf.log"
    fail=1
else
    "$tmp/strbuf" >/dev/null 2>&1
    strbuf_native=$?
    if [ -z "$strbuf_vm" ]; then
        say "vm == llvm (string buffer)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$strbuf_native" -eq "$strbuf_vm" ]; then
        say "vm == llvm (string buffer)" "ok ($strbuf_vm from both)"
    else
        say "vm == llvm (string buffer)" "MISMATCH — vm=$strbuf_vm native=$strbuf_native"
        fail=1
    fi
fi

# 4f. Owned `Vec[T]` (§12.2): the object has a stable address, the element block
#     is reallocated on growth, and appends through a `&mut Vec[u64]` parameter
#     must add to the caller's vector. Both executors must agree.
vecbuf_vm=$("$LAT" run "$root/scripts/vecbuf.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (vector)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/vecbuf.lat" --target llvm -o "$tmp/vecbuf" >"$tmp/vecbuf.log" 2>&1; then
    say "vm == llvm (vector)" "FAILED — see $tmp/vecbuf.log"
    fail=1
else
    "$tmp/vecbuf" >/dev/null 2>&1
    vecbuf_native=$?
    if [ -z "$vecbuf_vm" ]; then
        say "vm == llvm (vector)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$vecbuf_native" -eq "$vecbuf_vm" ]; then
        say "vm == llvm (vector)" "ok ($vecbuf_vm from both)"
    else
        say "vm == llvm (vector)" "MISMATCH — vm=$vecbuf_vm native=$vecbuf_native"
        fail=1
    fi
fi

# 4f2. A `Vec[T]` of *owning* elements (§12.2, D-01.2): the vector records what
#      its elements own, so `free`/`clear` release each `String` element and each
#      nested vector. Both executors must release the same things in the same
#      order and answer the same number.
vecown_vm=$("$LAT" run "$root/scripts/vecown.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (owning elements)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/vecown.lat" --target llvm -o "$tmp/vecown" >"$tmp/vecown.log" 2>&1; then
    say "vm == llvm (owning elements)" "FAILED — see $tmp/vecown.log"
    fail=1
else
    "$tmp/vecown" >/dev/null 2>&1
    vecown_native=$?
    if [ -z "$vecown_vm" ]; then
        say "vm == llvm (owning elements)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$vecown_native" -eq "$vecown_vm" ]; then
        say "vm == llvm (owning elements)" "ok ($vecown_vm from both)"
    else
        say "vm == llvm (owning elements)" "MISMATCH — vm=$vecown_vm native=$vecown_native"
        fail=1
    fi
fi

# 4f1. `VecDeque[T]` (§12.2, D-01.3): the same object as `Vec` with the front
#      operations, so the order after a front push past the first block is the
#      observable that matters — plus the owning-element drain, which is program
#      code (`__lat_drop_deque`), not a runtime kind.
vecdeque_vm=$("$LAT" run "$root/scripts/vecdeque.lat" 2>/dev/null)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (deque)" "skipped (needs clang and c-lib support)"
elif ! "$LAT" build "$root/scripts/vecdeque.lat" --target llvm -o "$tmp/vecdeque" >"$tmp/vecdeque.log" 2>&1; then
    say "vm == llvm (deque)" "FAILED — see $tmp/vecdeque.log"
    fail=1
else
    "$tmp/vecdeque" >/dev/null 2>&1
    vecdeque_native=$?
    if [ -z "$vecdeque_vm" ]; then
        say "vm == llvm (deque)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$vecdeque_native" -eq "$vecdeque_vm" ]; then
        say "vm == llvm (deque)" "ok ($vecdeque_vm from both)"
    else
        say "vm == llvm (deque)" "MISMATCH — vm=$vecdeque_vm native=$vecdeque_native"
        fail=1
    fi
fi

# 4f. The `format!`/`print!` expansion (§3.4, §12.2; D-35) is the one place where
#     a *value* is produced by two independent runtime implementations — Rust in
#     the VM, C natively — so the interesting question is not whether both run,
#     but whether they write the same bytes. Exit codes are compared (the program
#     returns the length of a `format!` result), and so is the printed text: the
#     VM's own entry-result line is dropped, because a native executable has no
#     such line.
fmt_vm_out=$("$LAT" run "$root/scripts/fmt.lat" 2>/dev/null | sed '$d')
fmt_vm_code=$("$LAT" run "$root/scripts/fmt.lat" 2>/dev/null | tail -n 1)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (format!)" "skipped (needs clang)"
elif ! "$LAT" build "$root/scripts/fmt.lat" --target llvm -o "$tmp/fmt" >"$tmp/fmt.log" 2>&1; then
    say "vm == llvm (format!)" "FAILED — see $tmp/fmt.log"
    fail=1
else
    fmt_native_out=$("$tmp/fmt" 2>/dev/null)
    "$tmp/fmt" >/dev/null 2>&1
    fmt_native_code=$?
    if [ -z "$fmt_vm_out" ]; then
        say "vm == llvm (format!)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$fmt_native_out" != "$fmt_vm_out" ]; then
        say "vm == llvm (format!)" "MISMATCH — the printed bytes differ"
        fail=1
    elif [ "$fmt_native_code" -ne "$fmt_vm_code" ]; then
        say "vm == llvm (format!)" "MISMATCH — vm=$fmt_vm_code native=$fmt_native_code"
        fail=1
    else
        say "vm == llvm (format!)" "ok ($fmt_vm_code from both; bytes agree)"
    fi
fi

# 4g. Places (§3.1 `Place`/`AssignOp`, §3.4; D-79) are the other half of that
#     question: a field store is a rebuilt aggregate in the VM and a store at an
#     L4 offset natively, so the *representation* differs by construction. The
#     printed bytes and the exit code (the program returns the sum it printed)
#     must not.
places_vm_out=$("$LAT" run "$root/scripts/places.lat" 2>/dev/null | sed '$d')
places_vm_code=$("$LAT" run "$root/scripts/places.lat" 2>/dev/null | tail -n 1)
if [ -z "$CC" ] || ! command -v clang >/dev/null 2>&1; then
    say "vm == llvm (places)" "skipped (needs clang)"
elif ! "$LAT" build "$root/scripts/places.lat" --target llvm -o "$tmp/places" >"$tmp/places.log" 2>&1; then
    say "vm == llvm (places)" "FAILED — see $tmp/places.log"
    fail=1
else
    places_native_out=$("$tmp/places" 2>/dev/null)
    "$tmp/places" >/dev/null 2>&1
    places_native_code=$?
    if [ -z "$places_vm_out" ]; then
        say "vm == llvm (places)" "FAILED — the VM rejected the program"
        fail=1
    elif [ "$places_native_out" != "$places_vm_out" ]; then
        say "vm == llvm (places)" "MISMATCH — the printed bytes differ"
        fail=1
    elif [ "$places_native_code" -ne "$places_vm_code" ]; then
        say "vm == llvm (places)" "MISMATCH — vm=$places_vm_code native=$places_native_code"
        fail=1
    else
        say "vm == llvm (places)" "ok ($places_vm_code from both; bytes agree)"
    fi
fi

# 5. The VM is the executor that works: prove it once per run.
if [ "$("$LAT" run "$root/stdlib/std/numeric.lat" --entry pow10 --arg 3 2>/dev/null)" = "1000" ]; then
    say "vm run pow10(3)" "ok (1000)"
else
    say "vm run pow10(3)" "FAILED"
    fail=1
fi

exit "$fail"
