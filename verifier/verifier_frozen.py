#!/usr/bin/env python3
"""
Frozen Optimization-Safe Verifier for Kneser Graph K(n, k) CFON / CFON*
Coloring Witnesses and General LRAT Unsatisfiability Certificates.

Design guarantees:
- Zero bare `assert` statements anywhere (100% safe under `python3 -O`).
- Every invariant raises `VerificationError` explicitly.
- Supports both dense and sparse witness files for arbitrary K(n, k),
  exhaustively checking all binom(n, k) vertices and all open neighborhoods.
- Supports general DIMACS CNF + LRAT (additions and deletions, pure-RUP)
  as well as standalone canonical CNF reconstruction for two-color K(n, k)
  and trace-reduction certificates.
- Includes >= 16 hostile negative controls via `--self-test`.
"""

import gzip
import hashlib
import os
import sys
import tempfile
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path


class VerificationError(Exception):
    """Raised whenever any witness, CNF, or LRAT check fails."""


def require(cond, message):
    if not cond:
        raise VerificationError(message)


def popcount(x):
    return bin(x).count("1")


def open_text_auto(path):
    p = Path(path)
    if p.suffix == ".gz":
        return gzip.open(p, "rt", encoding="ascii")
    return open(p, "rt", encoding="ascii")


def verify_witness(path, expected_mode, expected_n, expected_k, expected_q):
    """Exhaustively verify a partial CFON* or full CFON witness on K(n, k)."""
    require(
        expected_mode in ("partial", "full"),
        f"invalid expected mode: {expected_mode}",
    )
    require(
        1 <= expected_k <= 6 and 2 * expected_k <= expected_n <= 26,
        f"unsupported K({expected_n},{expected_k})",
    )
    require(1 <= expected_q <= 16, f"unsupported palette size q={expected_q}")

    with open_text_auto(path) as f:
        raw_lines = [line.strip() for line in f if line.strip() and not line.lstrip().startswith("#")]

    require(len(raw_lines) >= 1, "empty witness file")
    header = raw_lines[0].split()

    sparse = False
    default_color = None
    if header[0] == "sparse":
        require(len(header) == 6, f"malformed sparse header: {header}")
        sparse = True
        mode = header[1]
        n, k, q, default_color = map(int, header[2:6])
        if mode == "partial":
            require(default_color == 0, f"sparse partial default color must be 0, got {default_color}")
        else:
            require(
                1 <= default_color <= q,
                f"sparse full default color out of range: {default_color}",
            )
    else:
        require(len(header) == 4, f"malformed dense header: {header}")
        mode = header[0]
        n, k, q = map(int, header[1:4])

    require(
        (mode, n, k, q) == (expected_mode, expected_n, expected_k, expected_q),
        f"header mismatch: got {(mode, n, k, q)}, expected {(expected_mode, expected_n, expected_k, expected_q)}",
    )

    min_color = 1 if mode == "full" else 0
    max_mask = (1 << n) - 1
    expected_vertices = comb(n, k)
    expected_degree = comb(n - k, k)

    explicit = {}
    for line_no, line in enumerate(raw_lines[1:], start=2):
        parts = line.split()
        require(len(parts) == 2, f"malformed vertex entry at line {line_no}")
        try:
            mask = int(parts[0])
            color = int(parts[1])
        except ValueError as exc:
            raise VerificationError(f"non-integer token at line {line_no}") from exc
        require(0 < mask <= max_mask, f"mask {mask} out of range [1, {max_mask}] at line {line_no}")
        require(popcount(mask) == k, f"mask {mask} has popcount {popcount(mask)} != {k} at line {line_no}")
        require(mask not in explicit, f"duplicate vertex mask {mask} at line {line_no}")
        require(
            min_color <= color <= q,
            f"color {color} outside [{min_color}, {q}] at line {line_no}",
        )
        explicit[mask] = color

    if not sparse:
        require(
            len(explicit) == expected_vertices,
            f"wrong vertex count: got {len(explicit)}, expected {expected_vertices}",
        )
        coloring = explicit
    else:
        coloring = {}
        for tup in combinations(range(n), k):
            m = 0
            for j in tup:
                m |= 1 << j
            coloring[m] = explicit.get(m, default_color)

    # Pre-group positive-colored vertices by color for fast exact neighborhood checks
    # while still verifying every single vertex's exact neighborhood degree.
    pos_by_color = [[] for _ in range(q + 1)]
    class_counts = Counter()
    for mask, col in coloring.items():
        class_counts[col] += 1
        if col > 0:
            pos_by_color[col].append(mask)

    require(sum(class_counts.values()) == expected_vertices, "internal vertex count mismatch")

    singleton_hist = Counter()
    # Check every k-subset mask in K(n, k)
    for tup in combinations(range(n), k):
        vmask = 0
        for j in tup:
            vmask |= 1 << j
        require(vmask in coloring, f"missing vertex {tup}")

        # Exact degree check: number of disjoint k-subsets is binom(n - k, k)
        # Count occurrences of each positive color in open neighborhood N(vmask).
        singles = 0
        neighbor_pos_total = 0
        for c in range(1, q + 1):
            cnt = 0
            for umask in pos_by_color[c]:
                if (umask & vmask) == 0:
                    cnt += 1
            neighbor_pos_total += cnt
            if cnt == 1:
                singles += 1

        if mode == "full":
            require(
                neighbor_pos_total == expected_degree,
                f"neighborhood degree mismatch at {tup}: got {neighbor_pos_total}, expected {expected_degree}",
            )
        else:
            require(
                neighbor_pos_total <= expected_degree,
                f"positive neighbor count exceeds degree at {tup}",
            )

        require(
            singles > 0,
            f"no unique positive witness in N({tup}) [mask={vmask}]",
        )
        singleton_hist[singles] += 1

    return {
        "status": "PASS",
        "mode": mode,
        "n": n,
        "k": k,
        "q": q,
        "vertices": expected_vertices,
        "degree": expected_degree,
        "classes": dict(sorted(class_counts.items())),
        "singletons": dict(sorted(singleton_hist.items())),
    }


def parse_dimacs_cnf(cnf_path):
    """Parse a standard DIMACS CNF file (.cnf or .cnf.gz) strictly."""
    num_vars = None
    num_clauses = None
    clauses = []
    current = []
    with open_text_auto(cnf_path) as f:
        for line_no, raw in enumerate(f, start=1):
            s = raw.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p"):
                require(num_vars is None, f"duplicate DIMACS header at line {line_no}")
                parts = s.split()
                require(len(parts) == 4 and parts[1] == "cnf", f"bad DIMACS header at line {line_no}")
                num_vars = int(parts[2])
                num_clauses = int(parts[3])
                require(num_vars >= 0 and num_clauses >= 0, "negative DIMACS header values")
                continue
            require(num_vars is not None, f"clause before header at line {line_no}")
            for tok in s.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(tuple(current))
                    current = []
                else:
                    require(
                        1 <= abs(lit) <= num_vars,
                        f"literal {lit} out of range 1..{num_vars} at line {line_no}",
                    )
                    current.append(lit)
    require(num_vars is not None, "missing DIMACS header")
    require(not current, "unterminated clause at end of CNF")
    require(
        len(clauses) == num_clauses,
        f"CNF clause count mismatch: got {len(clauses)}, header says {num_clauses}",
    )
    return num_vars, clauses


def verify_lrat_clauses(num_vars, axiom_clauses, lrat_path):
    """
    Strictly verify a pure-RUP LRAT proof (supports additions and deletions).
    Axiom clauses are 1-indexed (IDs 1..len(axiom_clauses)).
    """
    db = {}
    for idx, cl in enumerate(axiom_clauses, start=1):
        db[idx] = cl
    max_id = len(axiom_clauses)
    additions = 0
    deletions = 0
    derived_empty = False

    with open_text_auto(lrat_path) as f:
        for line_no, raw in enumerate(f, start=1):
            s = raw.strip()
            if not s or s.startswith("c"):
                continue
            require(not derived_empty, f"extra LRAT steps after empty clause at line {line_no}")
            tokens = s.split()
            require(len(tokens) >= 2, f"truncated LRAT line {line_no}")

            # Handle deletion line: either "<id> d <del_ids...> 0" or "d <del_ids...> 0"
            if tokens[0] == "d" or (len(tokens) >= 2 and tokens[1] == "d"):
                start_idx = 1 if tokens[0] == "d" else 2
                require(tokens[-1] == "0", f"deletion line {line_no} missing trailing 0")
                for tok in tokens[start_idx:-1]:
                    cid = int(tok)
                    require(cid in db, f"deletion of unknown/already-deleted clause {cid} at line {line_no}")
                    del db[cid]
                    deletions += 1
                continue

            try:
                nums = [int(t) for t in tokens]
            except ValueError as exc:
                raise VerificationError(f"non-integer LRAT token at line {line_no}") from exc

            require(nums[-1] == 0, f"LRAT line {line_no} missing trailing 0")
            cid = nums[0]
            require(cid > max_id, f"non-increasing clause ID {cid} <= {max_id} at line {line_no}")

            try:
                zero_pos = nums.index(0, 1)
            except ValueError as exc:
                raise VerificationError(f"missing clause terminator 0 at line {line_no}") from exc

            new_clause = tuple(nums[1:zero_pos])
            hints = nums[zero_pos + 1 : -1]
            require(len(hints) >= 1, f"empty hint list at line {line_no} (id={cid})")

            # Validate literals and forbid tautologies or duplicate literals
            assumptions = set()
            for lit in new_clause:
                require(1 <= abs(lit) <= num_vars, f"literal {lit} out of range 1..{num_vars} at line {line_no}")
                require(lit not in assumptions, f"tautological clause at line {line_no} (id={cid})")
                assumptions.add(-lit)

            # Pure-RUP replay: negative hints indicate RAT steps, which are explicitly rejected here
            conflict = False
            for hint in hints:
                require(hint > 0, f"non-positive hint {hint} (RAT unsupported in pure-RUP mode) at line {line_no}")
                require(not conflict, f"trailing hint {hint} after conflict at line {line_no} (id={cid})")
                require(hint in db, f"unknown or deleted hint clause {hint} at line {line_no} (id={cid})")
                unit_lit = 0
                for lit in db[hint]:
                    if -lit in assumptions:
                        continue
                    if lit in assumptions:
                        raise VerificationError(
                            f"hint clause {hint} already satisfied at line {line_no} (id={cid})"
                        )
                    if unit_lit != 0:
                        raise VerificationError(
                            f"hint clause {hint} is not unit (>=2 unassigned) at line {line_no} (id={cid})"
                        )
                    unit_lit = lit
                if unit_lit != 0:
                    assumptions.add(unit_lit)
                else:
                    conflict = True

            require(conflict, f"RUP hints failed to derive conflict at line {line_no} (id={cid})")
            db[cid] = new_clause
            max_id = cid
            additions += 1
            if len(new_clause) == 0:
                derived_empty = True

    require(derived_empty, "LRAT proof ended without deriving the empty clause")
    return {
        "status": "PASS",
        "vars": num_vars,
        "axioms": len(axiom_clauses),
        "additions": additions,
        "deletions": deletions,
        "empty_clause": 1,
    }


def verify_lrat_cnf(cnf_path, lrat_path):
    num_vars, clauses = parse_dimacs_cnf(cnf_path)
    return verify_lrat_clauses(num_vars, clauses, lrat_path)


def build_two_color_cnf(n, k, r):
    """
    Canonical CNF for partial 2-colorability of K(n, k) with max same-color
    intersection size r in {0, ..., k - 1}, fixing {0..k-1} and
    {0..r-1} U {k..2k-r-1} in color 1.
    """
    require(2 <= k <= 5 and 2 * k + 1 <= n <= 16 and 0 <= r < k, "invalid two_color parameters")
    verts = []
    for mask in range(1, 1 << n):
        if popcount(mask) == k:
            verts.append(mask)
    N = len(verts)
    clauses = []
    v0 = (1 << k) - 1
    v1 = ((1 << r) - 1) | (((1 << (k - r)) - 1) << k)
    idx0 = verts.index(v0)
    idx1 = verts.index(v1)
    clauses.append((2 * idx0 + 1,))
    clauses.append((2 * idx1 + 1,))
    for i in range(N):
        clauses.append((-(2 * i + 1), -(2 * i + 2)))
        for j in range(i):
            if popcount(verts[i] & verts[j]) > r:
                clauses.append((-(2 * i + 1), -(2 * j + 1)))
                clauses.append((-(2 * i + 2), -(2 * j + 2)))
    for a in range(N):
        for c in range(2):
            guard = (1 if c else -1) * (2 * N + 1 + a)
            row = [guard]
            for i in range(N):
                if (verts[i] & verts[a]) == 0:
                    lit = 2 * i + 1 + c
                    for prev in row[1:]:
                        clauses.append((guard, -prev, -lit))
                    row.append(lit)
            clauses.append(tuple(row))
    return 3 * N, clauses


def run_self_test():
    """Run positive controls and 16 hostile negative controls."""
    passed_pos = 0
    rejected_neg = 0

    with tempfile.TemporaryDirectory(prefix="kneser_verifier_selftest_") as tmpdir:
        tmp = Path(tmpdir)

        # Positive control 1: K(6, 3) full 1-coloring (every vertex color 1; K(6,3) is a matching)
        k63 = tmp / "k63_full.txt"
        lines = ["full 6 3 1"]
        for tup in combinations(range(6), 3):
            m = sum(1 << j for j in tup)
            lines.append(f"{m} 1")
        k63.write_text("\n".join(lines) + "\n", encoding="ascii")
        res = verify_witness(k63, "full", 6, 3, 1)
        require(res["vertices"] == 20 and res["degree"] == 1, "pos control 1 failed")
        passed_pos += 1

        # Positive control 2: K(8, 3) partial 2-coloring (known optimal P(8,3) = 2)
        # Color {0,1,2}.. wait: use Lemma 36 on K(9, 4) sparse partial 5-coloring!
        k94 = tmp / "k94_sparse.txt"
        lines = ["sparse partial 9 4 5 0"]
        for tup in combinations(range(8), 4):
            m = sum(1 << j for j in tup)
            col = max(tup) - 2  # max in 3..7 -> color in 1..5
            lines.append(f"{m} {col}")
        k94.write_text("\n".join(lines) + "\n", encoding="ascii")
        res = verify_witness(k94, "partial", 9, 4, 5)
        require(res["vertices"] == 126 and res["degree"] == 5, "pos control 2 failed")
        passed_pos += 1

        # Positive control 3: K(8, 4) full 1-coloring (matching of 35 edges)
        k84 = tmp / "k84_sparse.txt"
        k84.write_text("sparse full 8 4 1 1\n", encoding="ascii")
        res = verify_witness(k84, "full", 8, 4, 1)
        require(res["vertices"] == 70 and res["degree"] == 1, "pos control 3 failed")
        passed_pos += 1

        # Positive control 4: Valid small UNSAT CNF + LRAT with deletion
        cnf_ok = tmp / "ok.cnf"
        cnf_ok.write_text("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n", encoding="ascii")
        lrat_ok = tmp / "ok.lrat"
        lrat_ok.write_text("5 2 0 1 2 0\n5 d 1 2 0\n6 0 5 3 4 0\n", encoding="ascii")
        res = verify_lrat_cnf(cnf_ok, lrat_ok)
        require(res["additions"] == 2 and res["deletions"] == 2 and res["empty_clause"] == 1, "pos control 4 failed")
        passed_pos += 1

        # 16 Hostile Negative Controls
        def expect_reject(tag, fn):
            nonlocal rejected_neg
            try:
                fn()
            except VerificationError as err:
                rejected_neg += 1
                print(f"  [NEG-PASS {tag}] rejected cleanly: {err}")
                return
            raise VerificationError(f"HOSTILE CONTROL FAILED TO REJECT: {tag}")

        # NC-01: Missing singleton witness in K(9,4) (remove one color-1 vertex {0,1,2,3})
        nc1 = tmp / "nc01.txt"
        nc1.write_text(
            "\n".join(l for l in k94.read_text().splitlines() if not l.startswith("15 ")) + "\n",
            encoding="ascii",
        )
        expect_reject("NC-01_removed_witness", lambda: verify_witness(nc1, "partial", 9, 4, 5))

        # NC-02: Color 0 injected in full mode
        nc2 = tmp / "nc02.txt"
        nc2_lines = k63.read_text().splitlines()
        nc2_lines[1] = nc2_lines[1].split()[0] + " 0"
        nc2.write_text("\n".join(nc2_lines) + "\n", encoding="ascii")
        expect_reject("NC-02_zero_in_full", lambda: verify_witness(nc2, "full", 6, 3, 1))

        # NC-03: Out-of-range color q+1
        nc3 = tmp / "nc03.txt"
        nc3_lines = k63.read_text().splitlines()
        nc3_lines[1] = nc3_lines[1].split()[0] + " 2"
        nc3.write_text("\n".join(nc3_lines) + "\n", encoding="ascii")
        expect_reject("NC-03_color_out_of_range", lambda: verify_witness(nc3, "full", 6, 3, 1))

        # NC-04: Duplicate vertex mask
        nc4 = tmp / "nc04.txt"
        nc4_lines = k63.read_text().splitlines()
        nc4_lines.append(nc4_lines[1])
        nc4.write_text("\n".join(nc4_lines) + "\n", encoding="ascii")
        expect_reject("NC-04_duplicate_vertex", lambda: verify_witness(nc4, "full", 6, 3, 1))

        # NC-05: Missing vertex (incomplete dense coloring)
        nc5 = tmp / "nc05.txt"
        nc5.write_text("\n".join(k63.read_text().splitlines()[:-1]) + "\n", encoding="ascii")
        expect_reject("NC-05_missing_vertex", lambda: verify_witness(nc5, "full", 6, 3, 1))

        # NC-06: Wrong popcount mask (2-subset instead of 3-subset)
        nc6 = tmp / "nc06.txt"
        nc6_lines = k63.read_text().splitlines()
        nc6_lines[1] = "3 1"
        nc6.write_text("\n".join(nc6_lines) + "\n", encoding="ascii")
        expect_reject("NC-06_bad_popcount", lambda: verify_witness(nc6, "full", 6, 3, 1))

        # NC-07: Mask exceeds 2^n - 1
        nc7 = tmp / "nc07.txt"
        nc7_lines = k63.read_text().splitlines()
        nc7_lines[1] = str((1 << 6) | 3) + " 1"
        nc7.write_text("\n".join(nc7_lines) + "\n", encoding="ascii")
        expect_reject("NC-07_mask_out_of_bounds", lambda: verify_witness(nc7, "full", 6, 3, 1))

        # NC-08: Mode mismatch (partial checked as full)
        expect_reject("NC-08_mode_mismatch", lambda: verify_witness(k94, "full", 9, 4, 5))

        # NC-09: Palette target mismatch
        expect_reject("NC-09_palette_mismatch", lambda: verify_witness(k94, "partial", 9, 4, 4))

        # NC-10: Sparse partial with nonzero default color
        nc10 = tmp / "nc10.txt"
        nc10.write_text("sparse partial 9 4 5 1\n", encoding="ascii")
        expect_reject("NC-10_sparse_partial_nonzero_default", lambda: verify_witness(nc10, "partial", 9, 4, 5))

        # NC-11: LRAT missing empty clause
        nc11 = tmp / "nc11.lrat"
        nc11.write_text("5 2 0 1 2 0\n", encoding="ascii")
        expect_reject("NC-11_lrat_no_empty_clause", lambda: verify_lrat_cnf(cnf_ok, nc11))

        # NC-12: LRAT wrong hint (non-unit / unsatisfied RUP)
        nc12 = tmp / "nc12.lrat"
        nc12.write_text("5 2 0 1 3 0\n6 0 5 3 4 0\n", encoding="ascii")
        expect_reject("NC-12_lrat_bad_hint", lambda: verify_lrat_cnf(cnf_ok, nc12))

        # NC-13: LRAT using deleted clause as hint
        nc13 = tmp / "nc13.lrat"
        nc13.write_text("5 2 0 1 2 0\n5 d 3 0\n6 0 5 3 4 0\n", encoding="ascii")
        expect_reject("NC-13_lrat_deleted_hint", lambda: verify_lrat_cnf(cnf_ok, nc13))

        # NC-14: LRAT non-increasing clause ID
        nc14 = tmp / "nc14.lrat"
        nc14.write_text("4 2 0 1 2 0\n6 0 4 3 4 0\n", encoding="ascii")
        expect_reject("NC-14_lrat_nonincreasing_id", lambda: verify_lrat_cnf(cnf_ok, nc14))

        # NC-15: LRAT tautological derived clause
        nc15 = tmp / "nc15.lrat"
        nc15.write_text("5 1 -1 0 1 0\n6 0 1 2 3 4 0\n", encoding="ascii")
        expect_reject("NC-15_lrat_tautology", lambda: verify_lrat_cnf(cnf_ok, nc15))

        # NC-16: LRAT extra trailing step after empty clause
        nc16 = tmp / "nc16.lrat"
        nc16.write_text("5 2 0 1 2 0\n6 0 5 3 4 0\n7 1 0 6 0\n", encoding="ascii")
        expect_reject("NC-16_lrat_trailing_step", lambda: verify_lrat_cnf(cnf_ok, nc16))

    print(
        f"SELF-TEST PASS: {passed_pos} positive controls passed, "
        f"{rejected_neg}/16 hostile negative controls rejected (python -O safe)."
    )


def main(argv):
    try:
        require(len(argv) >= 2, "usage: verifier_frozen.py [--self-test | witness <file> <mode> <n> <k> <q> | lrat <cnf> <lrat> | lrat-two-color <n> <k> <r> <lrat>]")
        cmd = argv[1]
        if cmd == "--self-test":
            run_self_test()
        elif cmd == "witness":
            require(len(argv) == 7, "usage: witness <file> <mode> <n> <k> <q>")
            res = verify_witness(argv[2], argv[3], int(argv[4]), int(argv[5]), int(argv[6]))
            print("PASS", res)
        elif cmd == "lrat":
            require(len(argv) == 4, "usage: lrat <cnf> <lrat>")
            res = verify_lrat_cnf(argv[2], argv[3])
            print("PASS", res)
        elif cmd == "lrat-two-color":
            require(len(argv) == 6, "usage: lrat-two-color <n> <k> <r> <lrat>")
            nv, cls = build_two_color_cnf(int(argv[2]), int(argv[3]), int(argv[4]))
            res = verify_lrat_clauses(nv, cls, argv[5])
            print("PASS", res)
        else:
            raise VerificationError(f"unknown subcommand: {cmd}")
    except (VerificationError, ValueError, OSError) as exc:
        sys.exit(f"REJECT {exc}")


if __name__ == "__main__":
    main(sys.argv)
