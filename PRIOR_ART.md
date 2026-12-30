# Prior-Art Survey and Baseline Calibration (Surveyed 2026-12-30)

Date of survey: 2026-12-30.

## 1. Definitions and Invariant Distinctions

For integers `k >= 2` and `n >= 2k`, the Kneser graph `K(n, k)` has vertex set `binom([n], k)` with edges between disjoint `k`-sets.

- **Partial CFON* (`P(n, k) = chi*_ON(K(n, k))`):** Minimum `q >= 1` such that assigning colors in `{0, 1, ..., q}` (`0` = uncolored, never witnesses) gives every vertex `X` at least one positive color appearing with multiplicity **exactly 1** in its open neighborhood `N(X)`. No properness condition is imposed.
- **Full (Complete) CFON (`F(n, k) = chi_ON(K(n, k))`):** Same condition with color `0` forbidden.
- **Distinction from adjacent invariants:** Unrestricted CFON/CFON* differs from *proper conflict-free coloring* (which adds properness and thus requires at least `chi(K(n, k)) = n - 2k + 2` colors), from *odd coloring / odd independence* (`arXiv:2509.20763`, parity-based conditions), and from *injective / 2-distance coloring* (where every color appears at most once in each neighborhood, e.g., Wayde Lyle, `doi:10.5281/zenodo.25789968`).

## 2. Primary Prior Literature

1. **Bhyravarapu and Kalyanasundaram (2019), "Conflict-Free Coloring on Open Neighborhoods", `arXiv:1910.00863`:**
   - **Lemma 18 & Footnote 3:** `F(n, k) <= k + 2` and `P(n, k) <= k + 1` for all `n >= 3k - 1`.
   - **Theorem 19 (proof credited to Rogers Mathew in the paper's acknowledgments):** `F(n, k) = k + 2` for all `n >= k(k + 1)^2 + 1` (`49` at `k = 3`, `101` at `k = 4`, `181` at `k = 5`). Section 6 notes that this bound can likely be relaxed.
   - **Routine quadratic repair (`n >= 2k^2 + 3k`):** Largest-class intersection counting tightens Theorem 19 to `34, 76, 142, 240, 374, 551` for `k = 3..8`, and a one-line pigeonhole repair of the published hitting-and-padding method already gives `F(n, k) = k + 2` for all `k >= 2` and `n >= 2k^2 + 3k` (`27, 44, 65, 90, 119, 152` for `k = 3..8`; see Section 2.1 of [FINAL_REPORT.md](FINAL_REPORT.md)). We adopt `2k^2 + 3k` as the honest routine full-coloring comparator, so the gain to `2k^2 - k` is `4k` (e.g., `44 -> 28` at `k = 4`).

2. **Bhyravarapu, Hartmann, Hoang, Kalyanasundaram, and Vinod Reddy (2021/2024), `arXiv:2105.08693` v4 / *Algorithmica* 86(7), 2250-2288 (2024), `doi:10.1007/s00453-024-01227-2`:**
   - **Remark 3:** `P(n, k) <= F(n, k) <= P(n, k) + 1`.
   - **Lemma 36:** `P(n, k) <= k + 1` (and `F(n, k) <= k + 2`) for all `n >= 2k + 1`.
   - **Theorem 35 & Lemma 37:** `P(n, k) = k + 1` for all `n >= 2k^2 + k` (`21` at `k = 3`, `36` at `k = 4`, `55` at `k = 5`), improving the cubic partial threshold of earlier preprint versions (`v1`/`v2`, Theorem 30).
   - **Section 8 Conjecture:** Conjectures `P(n, k) = k + 1` for all `n >= 2k + 1`.

3. **Shrey Shah (Oct 2026), `github.com/shrey-u-shah/CFON-Coloring-of-Kneser-Graphs` (commit `68d3d91465e1499faa9861a11a17c5ef3615f567`, last push 2026-11-28):**
   - First disproof of the Section 8 conjecture (7 pairs: `k = 2, n = 5, 6` and `k = 3, n = 7..11`).
   - Proves `P(n, k) >= 2` for all `n > 2k` via the invertible disjointness-matrix fractional-solution argument (`one-color-general.tex`).
   - Settles `k = 2` completely (`P = 2` for `n = 5, 6`; `P = 3` for `n >= 7`); proves `P(7, 3) = P(8, 3) = 2`; gives 3-colorings `P(n, 3) in [2, 3]` for `n = 9, 10, 11`; leaves `n = 12..20` open in `[2, 4]`. Contains zero `K(n, 4)` results.

4. **Design-Theory Prior Art for Exact Trace Threshold (`m >= 2k + 1`):**
   - **Donald L. Kreher and Rolf S. Rees (2001)**, *"A hole-size bound for incomplete t-wise balanced designs"*, *Journal of Combinatorial Designs* **9**(4), 269-284, `doi:10.1002/jcd.1011` (verified via Crossref on 2026-12-30). By complementing traces in `M`, an exact trace system with `|C| >= 2` on `m >= 2k + 1` points is a nontrivial Steiner `k`-wise balanced design (`lambda = 1`) whose blocks all have size `>= m - k > m/2`, excluded by Kreher and Rees's bound (proving Kramer's conjecture).
   - **Jacques Tits (1964)**, *Rend. Mat.* **23**, 166-184 (quoted in Michael Huber, *Steiner t-designs for large t*, `arXiv:0809.3117`, Theorem 4(a)), proves `v >= (t + 1)(k - t + 1)` for nontrivial Steiner `t`-designs (uniform block size).
   - Consequently, Theorem 3 (`m >= 2k + 1`) is attributed to Kreher and Rees (2001) / Tits (1964); this work contributes only an independent 10-line pigeonhole proof in trace-system form and its Lean 4 formalization (`trace_impossible_ge_2k_add_1`).

## 3. Literature and Registry Sweep (2026-12-30)

All statements of novelty in this repository are scoped to the following venues checked on 2026-12-30:

| Venue | Scope Checked (2026-12-30) | Outcome |
|---|---|---|
| arXiv API | `Kneser AND "conflict-free"` plus broader sweeps of `"conflict-free coloring"` (63 hits), `"colouring"` (10 hits), hypergraph conflict-free (31 hits), and recent Kneser-titled preprints (40 hits since 2025-06) | Exactly 2 Kneser CFON papers (`1910.00863v1`, `2105.08693v4`). No overlap among the broader sweeps. |
| Semantic Scholar & OpenAlex | Citing works of `1910.00863` and *Algorithmica* 2024 (`13` distinct citing records); full text searched for "Kneser" on 10 accessible records plus public TCS 2025 manuscript and related 2026 preprint | 0 hits for Kneser CFON. TCS 2025 (`10.1016/j.tcs.2025.115080`) has a public author manuscript (`https://people.iith.ac.in/~subruk/pdf/cf-bipartite.pdf`, 0 occurrences of "Kneser"; journal version not compared). Open-access LAGOS 2025 (`10.1016/j.procs.2025.10.319`, CC BY-NC-ND; ScienceDirect PDF returned HTTP 403) has an abstract on integer programming / branch-and-price, and the authors' related 2026 preprint `arXiv:2610.09154` has 0 occurrences of "Kneser". |
| Crossref & DataCite | Bibliographic queries for Kneser conflict-free coloring + DOI verification of `10.1007/s00453-024-01227-2` and `10.1002/jcd.1011` | Confirmed *Algorithmica* 2024 and Kreher & Rees (2001); no newer Kneser CFON record. |
| HAL, Zenodo, OEIS, zbMATH | Direct API queries (`Kneser`, `conflict-free`, `CFON`) | HAL `numFound: 0`; Zenodo 0 Kneser CFON records; OEIS `null`; zbMATH 3 records (only the known works). |
| GitHub | Repository search (`Kneser conflict-free`), code search, and Lean-restricted search | Only `shrey-u-shah/CFON-Coloring-of-Kneser-Graphs` (HEAD `68d3d914`, 2026-11-28). No Lean/Coq/Isabelle Kneser CFON repo found. |
| Hexagon (`hexagonmath.org`) | Atom API queries (`all:Kneser`: 30 entries; `all:conflict-free`: 2 entries) | 0 overlap with Kneser CFON. |
| Palomar Registry & rStation | Direct primary Palomar Registry API query (4,677 entries); rStation public search API (`CFON`, `conflict-free`, `Kneser`) | 0 CFON / Kneser conflict-free entries in Palomar (9 Kneser entries with 0 title overlap); 0 CFON hits and 0 relevant Kneser hits in rStation. |

**Coverage caveats:** Unindexed theses, publisher-blocked PDFs assessed via abstracts or preprints (including Wiley for Kreher and Rees 2001 and ScienceDirect for LAGOS 2025), private repositories, Coq/Isabelle archives beyond general GitHub code search, and commercial databases (Google Scholar, ProQuest, MathSciNet) are outside full-text coverage.
