#!/usr/bin/env python3
"""
Portable CNF regeneration and verification for all 50 UNSAT instances.

Compiles scripts/two.cpp, scripts/tri.cpp, scripts/search.cpp, and scripts/trim.cpp
into a temporary build directory (leaving the repository working tree free of
compiled binaries), regenerates all 50 DIMACS CNFs in memory, and checks both:
  1. Exact clause-multiset equality (sorted literal tuples, preserving multiplicity
     and signs, independent of clause ordering or formatting), and
  2. Exact byte-for-byte identity against the archived proofs/*.cnf.gz files.

Environment overrides:
  CXX              C++20 compiler (default: clang++ if found, else g++)
  CADICAL_INCLUDE  Directory containing cadical.hpp (auto-detected if unset)
  CADICAL_LIB      Directory containing libcadical (auto-detected if unset)

Zero bare `assert` statements (safe under `python3 -O`).
"""

import gzip
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
PROOFS_DIR = ROOT / "proofs"

sys.path.insert(0, str(SCRIPTS_DIR))
from trace import make as make_trace  # noqa: E402


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"REPRODUCE FAILED: {msg}")


def find_compiler():
    if os.environ.get("CXX"):
        return os.environ["CXX"]
    for cand in ("clang++", "g++", "c++"):
        if shutil.which(cand):
            return cand
    raise RuntimeError("No C++20 compiler found (set CXX)")


def find_cadical_dirs():
    inc = os.environ.get("CADICAL_INCLUDE")
    lib = os.environ.get("CADICAL_LIB")
    if not inc:
        for cand in ("/opt/homebrew/include", "/usr/local/include", "/usr/include"):
            if (Path(cand) / "cadical.hpp").exists():
                inc = cand
                break
    if not lib:
        for cand in ("/opt/homebrew/lib", "/usr/local/lib", "/usr/lib"):
            if any(Path(cand).glob("libcadical.*")):
                lib = cand
                break
    return inc, lib


def parse_cnf_multiset(raw_bytes):
    """Parse DIMACS CNF bytes into (num_vars, sorted list of sorted literal tuples)."""
    num_vars = None
    num_clauses = None
    clauses = []
    cur = []
    for raw in raw_bytes.decode("ascii").splitlines():
        s = raw.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p"):
            parts = s.split()
            require(len(parts) == 4 and parts[1] == "cnf", f"bad DIMACS header: {s}")
            num_vars = int(parts[2])
            num_clauses = int(parts[3])
            continue
        for tok in s.split():
            lit = int(tok)
            if lit == 0:
                clauses.append(tuple(sorted(cur)))
                cur = []
            else:
                cur.append(lit)
    require(num_vars is not None and not cur, "malformed DIMACS stream")
    require(len(clauses) == num_clauses, f"clause count mismatch: {len(clauses)} vs {num_clauses}")
    clauses.sort()
    return num_vars, clauses


def main():
    cxx = find_compiler()
    cadical_inc, cadical_lib = find_cadical_dirs()
    check_bytes = "--multiset-only" not in sys.argv[1:]

    with tempfile.TemporaryDirectory(prefix="kneser_cfon_build_") as tmpdir:
        build_dir = Path(tmpdir)
        for name in ("two", "tri", "search", "trim"):
            src = SCRIPTS_DIR / f"{name}.cpp"
            require(src.exists(), f"missing source file: {src}")
            out_bin = build_dir / name
            cmd = [cxx, "-std=c++20", "-O3", "-DNDEBUG", str(src), "-o", str(out_bin)]
            if name == "search":
                if cadical_inc:
                    cmd.append(f"-I{cadical_inc}")
                if cadical_lib:
                    cmd.append(f"-L{cadical_lib}")
                cmd.append("-lcadical")
            subprocess.run(cmd, check=True)

        def run_bin(name, *args):
            return subprocess.check_output([str(build_dir / name)] + [str(a) for a in args])

        def cases():
            for n, k in ((7, 3), (8, 3), (9, 4), (10, 4)):
                yield f"f{n}k{k}", run_bin("search", "full", n, k, 2, "cnf")
            for n in range(9, 13):
                for r in range(3):
                    yield f"p{n}k3r{r}h3", run_bin("two", n, 3, r, 3)
            for r in range(2):
                yield f"p11k4r{r}h4", run_bin("two", 11, 4, r, 4)
            for n in (11, 12, 13):
                for r in range(2 if n == 11 else 1, 4):
                    yield f"q{n}r{r}", run_bin("two", n, 4, r, 4, "strong")
            for n, r, d in [(13, 0, 0), (14, 0, 0)] + [(13, 1, i) for i in range(3, 7)]:
                yield f"s{n}r{r}d{d}", run_bin("tri", n, r, d)
            for n in (9, 10):
                for d in range(n - 6, 7):
                    for a in range(4):
                        for b in range(a, 4):
                            if b > d or a + b < d or a == b == d or (a, b) == (0, 3):
                                continue
                            yield f"t{n}d{d}a{a}b{b}l0", make_trace(n, d, a, b, 0).encode("ascii")

        seen = set()
        exact_byte_matches = 0
        multiset_matches = 0
        for name, data in cases():
            path = PROOFS_DIR / f"{name}.cnf.gz"
            require(path.exists(), f"missing archived CNF: {path}")
            archived = gzip.decompress(path.read_bytes())
            ms_gen = parse_cnf_multiset(data)
            ms_arc = parse_cnf_multiset(archived)
            require(ms_gen == ms_arc, f"clause-multiset mismatch on {name}")
            multiset_matches += 1
            if archived == data:
                exact_byte_matches += 1
            elif check_bytes:
                raise RuntimeError(f"byte-for-byte mismatch on {name} (clause multisets matched)")
            seen.add(path)
            print(f"MATCH {name} (vars={ms_arc[0]}, clauses={len(ms_arc[1])})", flush=True)

        expected_files = set(PROOFS_DIR.glob("*.cnf.gz"))
        require(seen == expected_files, f"inventory mismatch: extra={expected_files - seen}, missing={seen - expected_files}")
        print(
            f"ALL CNF CHECKS PASS: {multiset_matches}/50 exact clause-multiset matches, "
            f"{exact_byte_matches}/50 byte-for-byte generator matches."
        )


if __name__ == "__main__":
    main()
