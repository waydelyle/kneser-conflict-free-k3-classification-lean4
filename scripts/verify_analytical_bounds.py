#!/usr/bin/env python3
"""
Standalone numerical verification of all analytical inequalities, routine
quadratic baseline checks, transfer thresholds, and small-set exact-trace
equivalences.

Zero bare `assert` statements (safe under `python3 -O`).
"""

import random
from itertools import combinations
from math import comb


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def routine_largest_class_threshold(k):
    """
    Largest-class tightening of Bhyravarapu & Kalyanasundaram (2019) Theorem 19
    (proof credited to Rogers Mathew): smallest n where
    ceil(comb(n, k) / (k + 1)) - (comb(n, k) - comb(n - k, k)) >= 2.
    """
    for n in range(2 * k + 1, k * (k + 1) ** 2 + 10):
        lb = (comb(n, k) + k) // (k + 1)
        hits = comb(n, k) - comb(n - k, k)
        if lb - hits >= 2:
            if all(
                ((comb(m, k) + k) // (k + 1)) - (comb(m, k) - comb(m - k, k)) >= 2
                for m in range(n, k * (k + 1) ** 2 + 5)
            ):
                return n
    raise RuntimeError(f"No largest-class threshold found for k={k}")


def check_routine_quadratic_repair():
    """
    Verify the one-line pigeonhole repair of 2019 Theorem 19:
    F(n, k) >= k + 2 for all k >= 2, n >= 2k^2 + 3k.
    Check the algebra for k = 2..50 and run randomized sanity checks on full
    (k + 1)-colorings at (k, n) = (2, 14) and (3, 27).
    """
    for k in range(2, 51):
        n0 = 2 * k * k + 3 * k
        # After t <= k hits, comb(n0 - t, k) >= comb(n0 - k, k) > k + 1
        require(comb(n0 - k, k) > k + 1, f"pigeonhole step failed at k={k}")
        # Padding budget for t in 0..k: t + 2k(k + 1 - t) + (k - t) <= 2k(k + 1 - t) + k <= n0
        for t in range(k + 1):
            require(2 * k * (k + 1 - t) + k <= n0, f"padding budget failed at k={k}, t={t}")

    rng = random.Random(20261230)
    for k, n, trials in ((2, 14, 200), (3, 27, 40)):
        verts = list(combinations(range(n), k))
        q = k + 1
        for _ in range(trials):
            col = {v: rng.randint(1, q) for v in verts}
            chosen = set()
            live_verts = list(verts)
            while True:
                by_c = {c: [] for c in range(1, q + 1)}
                for v in live_verts:
                    by_c[col[v]].append(v)
                singletons = [c for c in range(1, q + 1) if len(by_c[c]) == 1]
                if not singletons:
                    break
                hit_v = by_c[singletons[0]][0]
                chosen.add(hit_v[0])
                live_verts = [v for v in live_verts if chosen.isdisjoint(v)]
            require(len(chosen) <= k, f"exceeded k hits at (k={k}, n={n})")
            forb = set(chosen)
            for c in range(1, q + 1):
                if len(by_c[c]) >= 2:
                    forb.update(by_c[c][0])
                    forb.update(by_c[c][1])
            rem = [x for x in range(n) if x not in forb]
            require(len(rem) >= k - len(chosen), f"padding failed at (k={k}, n={n})")
            bad = tuple(sorted(list(chosen) + rem[: k - len(chosen)]))
            counts = {c: 0 for c in range(1, q + 1)}
            for v in verts:
                if set(v).isdisjoint(bad):
                    counts[col[v]] += 1
            require(1 not in counts.values(), f"constructed vertex still had a unique witness at (k={k}, n={n})")


def main():
    # 1. Routine full-coloring baselines
    check_routine_quadratic_repair()
    expected_quad = {3: 27, 4: 44, 5: 65, 6: 90, 7: 119, 8: 152}
    expected_largest = {3: 34, 4: 76, 5: 142, 6: 240, 7: 374, 8: 551}
    for k in range(3, 9):
        require(2 * k * k + 3 * k == expected_quad[k], f"2k^2+3k mismatch at k={k}")
        got = routine_largest_class_threshold(k)
        require(got == expected_largest[k], f"largest-class threshold mismatch at k={k}: {got}")
    print("[PASS] Routine quadratic repair (2k^2 + 3k: 27, 44, 65, 90, 119, 152) and largest-class thresholds verified.")

    # 2. General-k partial-to-full transfer (q = k + 1)
    for k in range(2, 50):
        n0 = k * k + k + 2
        val = comb(n0 - k * k, k)
        require(val == (k + 2) * (k + 1) // 2 and val > k + 1, f"Lean transfer inequality failed at k={k}")
        require(comb((n0 - 1) - k * k, k) == k + 1, f"transfer tightness failed at k={k}")
        if k >= 3:
            # Theorem 2b: |W| <= k^2 - k + 2, n >= k^2 + 4
            n2b = k * k + 4
            require(comb(n2b - (k * k - k + 2), k) > k + 1, f"Theorem 2b failed at k={k}")
    print("[PASS] Partial-to-full transfer bounds verified: Lean n >= k^2 + k + 2 (k >= 2) and Theorem 2b n >= k^2 + 4 (k >= 3).")

    # 3. Specific transfer thresholds for k = 3 and k = 4
    require(comb(13 - 8, 3) == 10 > 4, "Theorem 2b k=3, n=13 failed")
    require(comb(14 - 9, 3) == 10 > 4, "Lean k=3, n=14 failed")
    require(comb(10 - 5, 4) == 5 > 2 and comb(9 - 5, 4) == 1 <= 2, "k=4, q=2 transfer failed")
    require(4 % (11 - 7) == 0, "k=4, n=11 divisor check failed")
    for n in range(12, 200):
        require(comb(n - 6, 4) > 3 and 4 % (n - 7) != 0, f"k=4, q=3 transfer failed at n={n}")
    require(comb(15 - 10, 4) == 5 > 4, "Theorem 2b k=4, q=4, n=15 failed")
    require(comb(17 - 12, 4) == 5 > 4 and comb(16 - 12, 4) == 1 <= 4, "Lean k=4, q=4, n=17 failed")
    require(comb(20 - 14, 4) == 15 > 5, "Theorem 2b k=4, q=5, n=20 failed")
    require(comb(22 - 16, 4) == 15 > 5 and comb(21 - 16, 4) == 5 <= 5, "Lean k=4, q=5, n=22 failed")
    print("[PASS] Specific k=3 and k=4 transfer inequalities verified.")

    # 4. General-k Padding-Barrier (Lean: n >= 2k^2 - k) & Beyond-Barrier (Tier 3: n >= 2k^2 - k - 1)
    for k in range(5, 100):
        require((k - 1) * (k - 2) > 2 * k, f"padding-barrier algebra failed at k={k}")
        require(2 * k * k - k - 1 >= k * k + k + 2, f"transfer dominance failed at k={k}")
        if k >= 6:
            require((k - 1) * (k - 2) > 2 * (k + 1), f"beyond-barrier algebra failed at k={k}")
    # Boundary k = 5, n = 44: equality (k-1)(k-2) = 12 = 2(k+1)
    require((5 - 1) * (5 - 2) == 2 * (5 + 1), "k=5 boundary equality failed")
    print("[PASS] Padding-barrier (n >= 2k^2 - k) and beyond-barrier (n >= 2k^2 - k - 1) algebra verified.")

    # 5. K(n, 4) m = 8 exact-trace packing bound (|T1 cap T2| <= 2)
    max_t4 = comb(8, 3) // comb(4, 3)
    cov_with_2 = comb(6, 2) + (comb(6, 2) // comb(3, 2)) * comb(5, 1) + max_t4
    cov_no_2 = (comb(8, 2) // comb(3, 2)) * comb(5, 1) + max_t4
    require(max_t4 == 14 and cov_with_2 == 54 < 70 and cov_no_2 == 59 < 70, "m=8 counting bound failed")
    print("[PASS] K(n,4) m=8 trace counting verified (max(54, 59) = 59 < 70).")

    # 6. Summary comparison table
    print("\n=== ASYMPTOTIC THRESHOLD SUMMARY (P(n,k)=k+1 and F(n,k)=k+2) ===")
    print(f"{'k':>2} | {'2019 Full':>9} | {'Largest-Cls':>11} | {'Quad Repair':>11} | {'2024 Part':>9} | {'Lean 4':>10} | {'Best Proven':>11}")
    print("-" * 79)
    for k in range(3, 9):
        f2019 = k * (k + 1) ** 2 + 1
        flarg = expected_largest[k]
        fquad = 2 * k * k + 3 * k
        p2024 = 2 * k * k + k
        lean_t = "18 (swap)" if k == 3 else str(2 * k * k - k)
        best_t = "13 (exact)" if k == 3 else ("28" if k == 4 else str(2 * k * k - k - 1))
        print(f"{k:2d} | {f2019:9d} | {flarg:11d} | {fquad:11d} | {p2024:9d} | {lean_t:>10} | {best_t:>11}")


if __name__ == "__main__":
    main()
