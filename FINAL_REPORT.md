# Conflict-Free Open-Neighborhood Colorings of Kneser Graphs: Complete Classification of K(n, 3), Improved Quadratic Thresholds for K(n, 4) and General K(n, k), and Pure Init-Only Lean 4 Formalization

Date: 2026-12-30

---

## 1. Executive Summary

We study unrestricted open-neighborhood conflict-free colorings of Kneser graphs `K(n, k)` (`k >= 2`, `n >= 2k`), whose vertices are `k`-element subsets of `[n] = {0, ..., n - 1}` with an edge between disjoint `k`-sets. Write `P(n, k) = chi*_ON(K(n, k))` for the **partial** CFON* chromatic number (color `0` marks an uncolored vertex and never witnesses; every vertex, including uncolored ones, must see at least one positive color with multiplicity **exactly 1** in its open neighborhood) and `F(n, k) = chi_ON(K(n, k))` for the **full (complete)** CFON chromatic number (color `0` is forbidden). No properness condition is imposed.

**Scope and invariant distinction:** Unrestricted CFON/CFON* differs from *proper* conflict-free coloring (which adds properness and therefore requires at least `chi(K(n, k)) = n - 2k + 2` colors), from *odd coloring* and *odd independence* (parity-based neighborhood conditions), and from *injective / 2-distance coloring* (where every color may appear at most once in each open neighborhood, as studied for Kneser graphs in `doi:10.5281/zenodo.25789968`). All priority comparisons below are dated and scoped to the literature and registries surveyed as of 2026-12-30 (Section 2.1 and [PRIOR_ART.md](PRIOR_ART.md)).

### Proof-Tier Calibration

To keep verification boundaries explicit throughout this report, every mathematical claim is assigned to one or more of three tiers:

- **Tier 1 (Lean 4.37.1 kernel-verified):** Proved in the pure `Init`-only Lean 4 project (`lean/`), verified by `lake build`, `lake env leanchecker --fresh`, and `#print axioms` using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). **Conditional transfer theorems** in Lean (of the form `P(n, k) >= q -> F(n, k) >= q + 1`) inherit the proof tier of their partial-nonexistence antecedent; in particular, at `k = 4, n = 17..19`, `transfer_k4_q4` proves only the implication `P(n, 4) >= 4 -> F(n, 4) >= 5` and gives no unconditional `F >= 5` bound.
- **Tier 2 (Machine-checked finite computation):** Exhaustive witness verification across all `binom(n, k)` vertices (`witnesses/*.txt`), exact DIMACS CNF clause-multiset verification (`proofs/*.cnf.gz`), and pure-RUP LRAT refutation replay (`proofs/*.lrat.gz` / `proofs/q11r2.lrat.gz.part*`).
- **Tier 3 (Human-verified combinatorial prose):** Unaided combinatorial arguments not yet formalized in Lean 4 or encoded into SAT, including the `n = 13` nonlinear companion-triple exclusion, the case reductions linking finite trace/direct LRATs to all `n = 13..15` triples, the `k = 3, n = 16, 17` linear/swap-loss exclusion, Theorem 2b (`n >= k^2 + 4` and `F(13, 3) >= 5` label refinement), the exceptional `F(11, 4) >= 4` proof, the `P(n, 4) >= 3` (`n = 12..15`) and `P(n, 4) >= 4` (`n = 20, 21`) exclusions, and the `n >= 2k^2 - k - 1` (`k >= 5`) beyond-barrier extension.

### Main Results (Best Located as of 2026-12-30)

1. **Complete Exact Classification of `K(n, 3)` for Every `n >= 6` (Zero Open Values):**
   - `n = 6`: `P(6, 3) = 1`, `F(6, 3) = 1` (matching existence via Tier 1 Lean `k63_full_1` and Tier 2 witnesses; zero-color exclusion follows immediately from the definition).
   - `n = 7, 8`: `P(n, 3) = 2`, `F(n, 3) = 3` (upper bounds: Shah 2026 and Tier 1 Lean `k73_*`, `k83_*`; `P >= 2` via Shah's one-color theorem; `F >= 3` via Tier 2 LRATs `f7k3`, `f8k3`).
   - `n = 9, 10, 11, 12`: `P(n, 3) = 3`, `F(n, 3) = 4`. At `n = 12`, a new 10-triple partial 3-coloring witness ([p12_k3.txt](witnesses/p12_k3.txt)) and its Remark 3 full 4-coloring ([f12_k3.txt](witnesses/f12_k3.txt)) settle `P(12, 3) = 3, F(12, 3) = 4` (with `P >= 3` certified by Tier 1 Lean `partial_k3_q2_n12` and Tier 2 LRATs `p12k3r*`, and `F >= 4` by Tier 1 `transfer_k3_q3_n9`).
   - `n >= 13`: `P(n, 3) = 4`, `F(n, 3) = 5`, proving that the asymptotic threshold for triples is the **exact sharp cutoff `n >= 13`** (improving the published partial threshold `n >= 21` from Bhyravarapu et al. 2024 and closing all 12 open integers `n = 9..20` in Shrey Shah's October 2026 table). At `n = 13`, `P(13, 3) >= 4` uses both Tier 2 (18 trace LRATs `t*` + 5 direct LRATs `s13r0d0`, `s13r1d3..6`) and Tier 3 (case reduction + nonlinear companion-triple proof), and `F(13, 3) >= 5` additionally uses Tier 3 Theorem 2b. For `n >= 14`, `F(n, 3) >= 5` uses Tier 1 Lean `transfer_k3_n14` applied to the partial lower bound (Tier 2 + Tier 3 at `n = 14, 15`; Tier 3 at `n = 16, 17`; Tier 1 Lean swap-loss for `n >= 18`).

2. **Resolution of the Published Conjecture for `k = 3` and New Counterexamples for `k = 4`:**
   - Section 8 of Bhyravarapu et al. (`arXiv:2105.08693v4` / *Algorithmica* 86(7), 2250-2288, 2024) conjectured that `P(n, k) = k + 1` for all `n >= 2k + 1`. **Shrey Shah** (2026) gave the first disproof via 7 pairs: `(5, 2), (6, 2), (7, 3), (8, 3), (9, 3), (10, 3), (11, 3)`.
   - Here we show that for `k = 3`, the conjectured equality `P(n, 3) = 4` holds **if and only if `n >= 13`** (adding the final counterexample `(12, 3)` and excluding `P <= 3` for all `n >= 13`). For `k = 4`, we construct explicit machine-verified partial 4-color witnesses (and Remark 3 full 5-color witnesses) for every `n = 9..18`, showing that `P(n, 4) = 5` **fails for all `n = 9..18`** (10 new counterexamples; at `n = 18`, only 9 colored 4-sets out of 3,060 vertices) and **holds for all `n >= 28`**.

3. **Improved Quadratic Thresholds for `K(n, 4)` and General `K(n, k)` (Lean 4 Kernel-Verified):**
   - **Routine quadratic baseline (re-based comparison):** Although Theorem 19 of Bhyravarapu and Kalyanasundaram (2019, `arXiv:1910.00863`; proof credited to **Rogers Mathew**) states a cubic full-coloring threshold `n >= k(k + 1)^2 + 1` (and largest-class intersection tightening gives `34, 76, 142, 240, 374, 551` for `k = 3..8`), a one-line pigeonhole repair of the published hitting-and-padding method already yields `F(n, k) = k + 2` for all `k >= 2` and **`n >= 2k^2 + 3k`** (`27, 44, 65, 90, 119, 152` for `k = 3..8`; proof in Section 2.1). Accordingly, the honest full-coloring baseline is quadratic `2k^2 + 3k`, not cubic.
   - **Padding-Barrier Theorem (`k >= 4`, Tier 1 Lean 4):** For **every `k >= 4`** and **every `n >= 2k^2 - k`**,
     $$P(n, k) = k + 1 \quad \text{and} \quad F(n, k) = k + 2.$$
     This lowers the published *Algorithmica* 2024 partial threshold `2k^2 + k` by `2k` (to `2k^2 - k`) and lowers the routine quadratic full baseline `2k^2 + 3k` by `4k` (e.g., **`44 -> 28` at `k = 4`**, `65 -> 45` at `k = 5`, `90 -> 66` at `k = 6`, `119 -> 91` at `k = 7`, `152 -> 120` at `k = 8`; relative to published 2019 Theorem 19, `101 -> 28` at `k = 4`).
   - **Beyond-Barrier Extension (`k >= 5`, Tier 3 prose proof outside Lean):** A refined singleton-elimination and swap-loss analysis pushes the sufficient threshold one further point to **`n >= 2k^2 - k - 1`** for every `k >= 5` (`44, 65, 90, 119` for `k = 5..8`).

4. **Exact Values and Narrowed Intervals Across `K(n, 4)` (`n = 8..27`):**
   - Exact values are established for `n = 8` (`P = 1, F = 1`), `n = 9, 10` (`P = 2, F = 3`), and `n = 11, 12` (`P = 3, F = 4`, including a Tier 3 exceptional structural proof of `F(11, 4) >= 4` where `(b - 1)(n - 7) = 4` admits `b = 2`).
   - Lower bounds establish `P(n, 4) >= 3, F(n, 4) >= 4` for all `n >= 11` (Tier 2 + Tier 3 for `n = 11..15`, Tier 1 Lean `partial_k4_q2_n16` / `full_k4_q3_n16` for `n >= 16`) and `P(n, 4) >= 4, F(n, 4) >= 5` for all `n >= 20` (Tier 3 combinatorial exclusion at `n = 20, 21` + Tier 1 Lean conditional `transfer_k4_q4`; unconditional Tier 1 Lean `partial_lower_k4_n22` / `full_lower_k4_n22` for `n >= 22`).
   - Narrow open intervals remain only on `n = 13..27`: `P(n, 4) in [3, 4], F(n, 4) in [4, 5]` for `n = 13..18`; `P(19, 4) in [3, 5], F(19, 4) in [4, 6]`; and `P(n, 4) in [4, 5], F(n, 4) in [5, 6]` for `n = 20..27`.

5. **Pure `Init`-Only Lean 4.37.1 Formalization (`5,336` lines across 5 modules, `5,342` including root; Zero Mathlib, Zero `sorry`, Zero `native_decide`):**
   - Standalone Lake project in [lean/](lean/) with zero external packages (`lake-manifest.json` has `packages: []`), verified via cold `lake clean && lake build` and `lake env leanchecker --fresh`.
   - The default Lake target (`AxiomsCheck.lean`) checks **46 main theorems**, all depending only on `[propext, Classical.choice, Quot.sound]`. Separately, **5 typed checker regression statements** (`parity_*` in `WitnessChecker.lean`) depend only on `[propext, Classical.choice]`. The Lean formalization proves soundness of its typed computable checkers (`sound_checkSparsePartialCFON`, `sound_checkFullCFON`) and those 5 regression checks; it does not formalize a universal cross-language equivalence with the Python text parser in [verifier/verifier_frozen.py](verifier/verifier_frozen.py).

![Kneser CFON classification and intervals](figures/kneser_cfon_classification.png)

---

## 2. Prior-Art Comparison and Proof-Tier Calibration

### 2.1 Primary Prior Literature and Routine Quadratic Baseline (Surveyed 2026-12-30)

1. **Bhyravarapu and Kalyanasundaram (2019), "Conflict-Free Coloring on Open Neighborhoods", `arXiv:1910.00863`:**
   - **Lemma 18:** `F(n, k) <= k + 2` for `n >= 3k - 1` (`n >= 8` for `k = 3`, `n >= 11` for `k = 4`).
   - **Lemma 18, Footnote 3:** Recoloring class `k + 2` to `0` yields `P(n, k) <= k + 1` for `n >= 3k - 1`.
   - **Theorem 19 (proof credited to Rogers Mathew in the paper's acknowledgments):** `F(n, k) = k + 2` for `n >= k(k + 1)^2 + 1` (`n >= 49` for `k = 3`, `n >= 101` for `k = 4`, `n >= 181` for `k = 5`). Section 6 (Discussion) notes that this requirement on `n` can likely be relaxed.
   - **Routine quadratic baseline (`n >= 2k^2 + 3k`):** Tightening the largest-class step in Theorem 19 with exact intersection counts `ceil(binom(n, k) / (k + 1)) - (binom(n, k) - binom(n - k, k)) >= 2` lowers the cubic threshold to `34, 76, 142, 240, 374, 551` for `k = 3..8`. More importantly, one pigeonhole line repairs Theorem 19 directly to a **quadratic** baseline without tracking the largest class: suppose all `k`-sets are colored with `k + 1` colors and iteratively hit any singleton surviving color class by choosing one point in it. After `t <= k` chosen points, `binom(n - t, k) >= binom(n - k, k) > k + 1` sets avoid the chosen points and every one is colored, so some class still has at least 2 survivors while each hit class has 0; thus `t <= k` always holds. When iteration stops with `t` hits, at most `k + 1 - t` classes remain live (each with `>= 2` survivors). Protecting two survivors per live class and choosing the remaining `k - t` points outside `t + 2k(k + 1 - t)` forbidden points requires `n >= 2k(k + 1 - t) + k`, whose worst case `t = 0` is **`n >= 2k^2 + 3k`** (`27, 44, 65, 90, 119, 152` for `k = 3..8`). All full-coloring comparisons below are re-based against this routine `2k^2 + 3k` baseline (giving an honest `4k` improvement down to `2k^2 - k`).
2. **Bhyravarapu, Hartmann, Hoang, Kalyanasundaram, and Vinod Reddy (2021/2024), `arXiv:2105.08693` v4 / *Algorithmica* 86(7), 2250-2288 (2024), `doi:10.1007/s00453-024-01227-2`:**
   - **Remark 3:** `P(n, k) <= F(n, k) <= P(n, k) + 1`, noting it is not always clear whether the extra color is necessary.
   - **Lemma 36:** `P(n, k) <= k + 1` for all `n >= 2k + 1` (and `F(n, k) <= k + 2` via Remark 3). Every asymptotic upper bound `k + 1` (partial) and `k + 2` (full) is prior work.
   - **Theorem 35 & Lemma 37:** `P(n, k) = k + 1` for `n >= 2k^2 + k` (`n >= 21` for `k = 3`, `n >= 36` for `k = 4`, `n >= 55` for `k = 5`). Moving the partial threshold from cubic (`v1`/`v2` Theorem 30) to quadratic (`v3`/`v4`) and the shared hitting-and-padding framework are credited to these authors.
   - **Section 8 Conjecture:** States *"We conjecture that this bound is tight for all n >= 2k + 1"* (i.e., `P(n, k) = k + 1` for all `n >= 2k + 1`).
3. **Shrey Shah (Oct 2026), `github.com/shrey-u-shah/CFON-Coloring-of-Kneser-Graphs` (commit `68d3d91465e1499faa9861a11a17c5ef3615f567`, last push 2026-11-28):**
   - First disproof of the Section 8 conjecture (7 pairs: `k = 2, n = 5, 6` and `k = 3, n = 7..11`).
   - Proves `P(n, k) >= 2` for all `n > 2k` via the invertible disjointness-matrix fractional-solution argument (`one-color-general.tex`).
   - Resolves `k = 2` completely (`P = 2` for `n = 5, 6`; `P = 3` for `n >= 7`); gives `P(7, 3) = P(8, 3) = 2`, explicit 3-colorings `P(n, 3) in [2, 3]` for `n = 9, 10, 11`, and leaves `n = 12..20` open in `[2, 4]`. Contains zero `K(n, 4)` results.
4. **Design-Theory Prior Art for Theorem 3 (Exact Trace Threshold `m >= 2k + 1`):**
   - **Donald L. Kreher and Rolf S. Rees (2001)**, "A hole-size bound for incomplete t-wise balanced designs", *Journal of Combinatorial Designs* **9**(4), 269-284, `doi:10.1002/jcd.1011` (proves Kramer's conjecture that maximal block size in a nontrivial Steiner `t`-wise balanced design is at most `v/2` for odd `t` and `(v - 1)/2` for even `t`; by complementation of traces in `M`, an exact trace system with `|C| >= 2` on `m >= 2k + 1` points corresponds to a nontrivial Steiner `k`-wise balanced design with all block sizes `>= m - k > m/2`, giving Theorem 3).
   - **Jacques Tits (1964)**, *Rend. Mat.* **23**, 166-184 (as quoted in `arXiv:0809.3117`, Theorem 4(a): `v >= (t + 1)(k - t + 1)` for nontrivial Steiner `t`-designs, covering the uniform-size case and yielding a direct counting proof for general block sizes).
   - Accordingly, we do **not** claim Theorem 3 as a new mathematical theorem; we contribute a self-contained 10-line pigeonhole proof in trace-system form and its pure `Init`-only Lean 4 formalization (`trace_impossible_ge_2k_add_1`).
5. **Surveyed Venues (2026-12-30; details in [PRIOR_ART.md](PRIOR_ART.md)):**
   - Surveyed across arXiv (2 Kneser CFON papers `1910.00863v1` and `2105.08693v4`, plus broader conflict-free and Kneser title sweeps), Semantic Scholar and OpenAlex citing-work sweeps (full-text search of accessible citing papers, including the public author manuscript for TCS 2025 `10.1016/j.tcs.2025.115080` at `https://people.iith.ac.in/~subruk/pdf/cf-bipartite.pdf` which has 0 occurrences of "Kneser", and abstract plus related-preprint `arXiv:2610.09154` check for open-access LAGOS 2025 `10.1016/j.procs.2025.10.319` whose ScienceDirect PDF returned HTTP 403), Crossref, DataCite, HAL (`numFound: 0`), Zenodo (0 matching Kneser CFON records), Hexagon (30 Kneser + 2 conflict-free hits, 0 overlap), OEIS (`null`), GitHub repository and code search (only Shah's repository), Palomar Registry primary API (4,677 entries: 0 CFON / Kneser conflict-free entries, 9 Kneser entries with 0 title overlap), rStation public search API (0 CFON hits), and zbMATH (3 records, all the known works). Unindexed theses, publisher-blocked PDFs assessed via abstracts/preprints, private repositories, Coq/Isabelle archives beyond general code search, and Google Scholar/ProQuest/MathSciNet are outside full-text coverage.

### 2.2 Master Table 1: Complete `K(n, 3)` Classification (All `n >= 6`, Zero Open Values)

| `n` | Prior Partial `P(n, 3)` | Prior / Routine Full `F(n, 3)` | Exact `P(n, 3)` Here | Exact `F(n, 3)` Here | Proof Tiers and Explicit Dependencies |
|---|---|---|---|---|---|
| `6` | `1` (matching) | `1` (matching) | `1` | `1` | Tier 1 (`k63_full_1`) + Tier 2 (`p6_k3.txt`, `f6_k3.txt`) prove existence; zero-color exclusion is immediate from definition (Tier 3) |
| `7, 8` | `2` (Shah 2026) | `2..3` (Shah + Rem. 3) | `2` | `3` | Upper: Shah 2026, Tier 1 (`k73_*`, `k83_*`), Tier 2 witnesses. Lower: `P >= 2` (Shah 2026, Tier 3), `F >= 3` (Tier 2 LRATs `f7k3`, `f8k3`) |
| `9, 10, 11` | `2..3` (Shah 2026) | `2..4` (Shah + Rem. 3) | `3` | `4` | Upper: Shah 2026, Tier 2 witnesses. Lower: `P >= 3` (Tier 2 LRATs `p9..11k3r*` + Tier 3 max-`r` reduction); `F >= 4` (Tier 1 conditional `transfer_k3_q3_n9`, inheriting Tier 2/3 antecedent) |
| `12` | `2..4` (Shah 2026) | `2..5` (2019 Lem. 18) | `3` | `4` | **NEW EXACT:** Upper via Tier 2 10-triple witness (`p12_k3.txt`, `f12_k3.txt`). Lower: `P >= 3` (Tier 1 `partial_k3_q2_n12` + Tier 2 LRATs `p12k3r*`); `F >= 4` (Tier 1 `transfer_k3_q3_n9`, unconditional via `partial_k3_q2_n12`) |
| `13` | `2..4` (Shah 2026) | `2..5` (2019 Lem. 18) | `4` | `5` | **NEW EXACT:** Upper via Lemma 36 + Rem. 3 (Tier 1). Lower: `P >= 4` requires **Tier 2** (18 trace LRATs `t*` + 5 direct LRATs `s13r0d0`, `s13r1d3..6`) AND **Tier 3** (case reduction + nonlinear companion proof); `F >= 5` additionally requires **Tier 3** Theorem 2b (`card(W) <= 8`) |
| `14` | `2..4` (Shah 2026) | `2..5` (2019 Lem. 18) | `4` | `5` | **NEW EXACT:** Upper via Lemma 36 + Rem. 3 (Tier 1). Lower: `P >= 4` requires **Tier 2** (18 trace LRATs `t*` + direct LRAT `s14r0d0`) AND **Tier 3** (case reduction); `F >= 5` via Tier 1 conditional `transfer_k3_n14` (inheriting Tier 2/3 antecedent) |
| `15` | `2..4` (Shah 2026) | `2..5` (2019 Lem. 18) | `4` | `5` | **NEW EXACT:** Lower `P >= 4` requires **Tier 2** (18 trace LRATs `t*`) AND **Tier 3** (trace/linear case reduction); `F >= 5` via Tier 1 conditional `transfer_k3_n14` (inheriting Tier 2/3 antecedent) |
| `16, 17` | `2..4` (Shah 2026) | `2..5` (2019 Lem. 18) | `4` | `5` | **NEW EXACT:** Lower `P >= 4` via **Tier 3** combinatorial linear/swap-loss counting (also covered by Tier 2/3 trace reduction); `F >= 5` via Tier 1 conditional `transfer_k3_n14` (inheriting Tier 3 antecedent) |
| `18..20` | `2..4` (Shah 2026) | `2..5` (2019 Lem. 18) | `4` | `5` | **NEW EXACT:** Unconditional **Tier 1** (Lean `partial_lower_swap_loss_general` + `transfer_k3_n14` + `lemma36_partial_upper` + `full_upper_k_plus_2`) |
| `21..26` | `4` (Alg. 2024) | `4..5` (Alg. 2024 + Rem. 3) | `4` | `5` | Prior partial (`2024`) + **NEW FULL EXACT** via unconditional **Tier 1** (Lean `transfer_k3_n14` + `partial_lower_swap_loss_general`) |
| `27..33` | `4` (Alg. 2024) | `5` (routine `2k^2+3k` repair) | `4` | `5` | Routine quadratic repair of 2019 Theorem 19 (`2k^2 + 3k = 27`, Section 2.1) + unconditional **Tier 1** Lean |
| `34..48` | `4` (Alg. 2024) | `5` (routine `2k^2+3k` & largest-class) | `4` | `5` | Routine repair / largest-class tightening of 2019 Theorem 19 + **Tier 1** Lean |
| `>= 49` | `4` (Alg. 2024) | `5` (2019 Thm 19) | `4` | `5` | Prior work (`arXiv:1910.00863` Thm 19, *Algorithmica* 2024 Thm 35) + **Tier 1** Lean |

*Note on upper bounds for `K(n, 3)`:* `P(12, 3) <= 3` (and `F(12, 3) <= 4`) is a new upper bound (improving Lemma 36's `4` and Lemma 18's `5`). All other upper bounds (`n = 7..11` from Shah 2026; `n >= 13` from 2019 Lemma 18 + Footnote 3 and 2021/2024 Lemma 36 + Remark 3) are prior work.

### 2.3 Master Table 2: Exact Values, Narrowed Intervals, and Thresholds for `K(n, 4)` (`n >= 8`)

| `n` | Prior Partial `P(n, 4)` | Prior / Routine Full `F(n, 4)` | Partial `P(n, 4)` Here | Full `F(n, 4)` Here | Proof Tiers and Explicit Dependencies |
|---|---|---|---|---|---|
| `8` | `1` (matching) | `1` (matching) | `1` | `1` | Tier 1 (`k84_full_1`) + Tier 2 (`p8_k4.txt`, `f8_k4.txt`) prove existence; zero-color exclusion is immediate from definition (Tier 3) |
| `9` | `2..5` | `2..6` | `2` | `3` | **NEW EXACT:** Upper via Tier 2 witnesses (`p9_k4.txt`, `f9_k4.txt`). Lower: `P >= 2` (Tier 1 `partial_lower_2qk_add_1` at `q = 1`, also Shah 2026 Tier 3), `F >= 3` (Tier 2 LRAT `f9k4`) |
| `10` | `2..5` | `2..6` | `2` | `3` | **NEW EXACT:** Upper via Tier 2 witnesses (`p10_k4.txt`, `f10_k4.txt`). Lower: `P >= 2` (Tier 1 `partial_lower_2qk_add_1` at `q = 1`), `F >= 3` (Tier 1 `transfer_k4_q2` + Tier 2 LRAT `f10k4`) |
| `11` | `2..5` | `2..6` | `3` | `4` | **NEW EXACT:** Upper via Tier 2 witnesses (`p11_k4.txt`, `f11_k4.txt`). Lower: `P >= 3` requires **Tier 2** (4 LRATs `p11k4r0..1`, `q11r2..3`) AND **Tier 3** (hitting/case reduction); `F >= 4` requires **Tier 3** exceptional combinatorial proof |
| `12` | `2..5` | `2..6` | `3` | `4` | **NEW EXACT:** Upper via Tier 2 witnesses (`p12_k4.txt` + 4 alternates). Lower: `P >= 3` requires **Tier 2** (3 LRATs `q12r1..3`) AND **Tier 3** (matching size `16 > 12` + hitting reduction); `F >= 4` via Tier 1 conditional `transfer_k4_q3_n12` (inheriting Tier 2/3 antecedent) |
| `13` | `2..5` | `2..6` | `3..4` | `4..5` | **NEW UPPER & LOWER:** Upper via Tier 2 witnesses (`p13_k4.txt`, `f13_k4.txt`). Lower: `P >= 3` via **Tier 2** (`q13r1..3`) + **Tier 3** (matching/hitting); `F >= 4` via Tier 1 conditional `transfer_k4_q3_n12` (inheriting Tier 2/3 antecedent) |
| `14, 15` | `2..5` | `2..6` | `3..4` | `4..5` | **NEW UPPER & LOWER:** Upper via Tier 2 witnesses (`p14..15_k4.txt`, `f14..15_k4.txt`). Lower: `P >= 3` via **Tier 3** single-trace obstructions; `F >= 4` via Tier 1 conditional `transfer_k4_q3_n12` (inheriting Tier 3 antecedent) |
| `16..18` | `2..5` | `2..6` | `3..4` | `4..5` | **NEW UPPER & LOWER:** Upper via Tier 2 witnesses (`p16..18_k4.txt`, `f16..18_k4.txt`). Lower: `P >= 3, F >= 4` via unconditional **Tier 1** (`partial_k4_q2_n16`, `full_k4_q3_n16`). Note: `transfer_k4_q4` (`n >= 17`) gives no `F >= 5` here because `P <= 4` |
| `19` | `2..5` | `2..6` | `3..5` | `4..6` | Lower `P >= 3, F >= 4` via unconditional **Tier 1** (`partial_k4_q2_n16`, `full_k4_q3_n16`); upper via Lemma 36 + Rem. 3 (Tier 1). Note: `transfer_k4_q4` gives no `F >= 5` because `P(19, 4) >= 4` is open |
| `20, 21` | `2..5` | `2..6` | `4..5` | `5..6` | **NEW LOWER:** `P >= 4` via **Tier 3** combinatorial 14-point/union-7/matching exclusion; `F >= 5` via Tier 1 conditional `transfer_k4_q4` (inheriting Tier 3 antecedent) |
| `22..27` | `2..5` | `2..6` | `4..5` | `5..6` | **NEW LOWER:** Unconditional **Tier 1** (Lean `partial_lower_k4_n22`, `full_lower_k4_n22`); upper via Lemma 36 + Rem. 3 |
| `28..35` | `2..5` | `2..6` | `5` | `6` | **NEW EXACT:** Unconditional **Tier 1** (Lean `partial_lower_k4_n28`, `full_lower_k4_n28`, `lemma36_partial_upper`, `full_upper_k_plus_2`) |
| `36..43` | `5` (Alg. 2024) | `5..6` (Alg. 2024 + Rem. 3) | `5` | `6` | Prior partial (`2024`) + **NEW FULL EXACT** via unconditional **Tier 1** (Lean `full_lower_k4_n28`) |
| `44..75` | `5` (Alg. 2024) | `6` (routine `2k^2+3k` repair) | `5` | `6` | Routine quadratic repair of 2019 Theorem 19 (`2k^2 + 3k = 44`, Section 2.1) + unconditional **Tier 1** Lean |
| `76..100` | `5` (Alg. 2024) | `6` (routine `2k^2+3k` & largest-class) | `5` | `6` | Routine repair / largest-class tightening of 2019 Theorem 19 + **Tier 1** Lean |
| `>= 101` | `5` (Alg. 2024) | `6` (2019 Thm 19) | `5` | `6` | Prior work (`arXiv:1910.00863` Thm 19, *Algorithmica* 2024 Thm 35) + **Tier 1** Lean |

### 2.4 Master Table 3: Sufficient Asymptotic Thresholds for `P(n, k) = k + 1` and `F(n, k) = k + 2` Across General `k`

| `k` | 2019 Full Thm 19 (`k(k+1)^2+1`) | 2019 Largest-Class Tightening | Routine Quad Full Repair (`2k^2+3k`) | 2024 Partial Thm 35 (`2k^2+k`) | Here: Tier 1 Lean 4 (P & F) | Here: Best Proven (P & F) | Conditional Transfer `n_0` (Tier 1 `k^2+k+2` / Tier 3 `k^2+4`) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `49` | `34` | `27` | `21` | `18` (swap-loss) | `13` (exact; Tier 2+3) | `14` / `13` |
| `4` | `101` | `76` | `44` | `36` | `28` | `28` (Tier 1) | `22` / `20` |
| `5` | `181` | `142` | `65` | `55` | `45` | `44` (Tier 3 prose) | `32` / `29` |
| `6` | `295` | `240` | `90` | `78` | `66` | `65` (Tier 3 prose) | `44` / `40` |
| `7` | `449` | `374` | `119` | `105` | `91` | `90` (Tier 3 prose) | `58` / `53` |
| `8` | `649` | `551` | `152` | `136` | `120` | `119` (Tier 3 prose) | `74` / `68` |
| General `k >= 5` | `k(k+1)^2 + 1` | `~k^3` | `2k^2 + 3k` | `2k^2 + k` | `2k^2 - k` | `2k^2 - k - 1` (Tier 3) | `k^2 + k + 2` / `k^2 + 4` |

![Asymptotic threshold comparison across k = 3..8](figures/kneser_cfon_thresholds.png)

*Calibration note on terminology:* The threshold `m >= 2k + 1` in Theorem 3 (known via Kreher and Rees 2001 / Tits 1964) is tight for abstract exact trace systems (attained by all `k`-sets on `m = 2k`), which does not by itself imply sharpness of any graph coloring threshold; similarly, the union bound `|W| <= (q - 1)k` in Theorem 1(1) is tight for arbitrary surjective label maps (`q - 1` disjoint `k`-sets for labels `2..q`). All general `n`-thresholds above (`2k^2 - k`, `2k^2 - k - 1`, `k^2 + k + 2`, `k^2 + 4`, `n >= 28` for `k = 4`) are **sufficient** thresholds. Only the triple asymptotic cutoff `n >= 13` for `k = 3` is proved **exact** (because `P(12, 3) = 3, F(12, 3) = 4`).

---

## 3. Core Analytical and Formalized Theorems

Theorems 1, 2, 3, 4, 5, and 6 in Sections 3.1-3.3 (explicitly excluding **Theorem 2b**, which is a **Tier 3 prose proof** outside Lean) are **Tier 1 Lean 4 kernel-verified** (exact Lean declaration names cited). Sections 3.4-3.6 summarize the **Tier 3** (`2k^2 - k - 1`) and **Tier 2 + Tier 3** (`K(n, 3)` `n = 6..14` and `K(n, 4)` `n = 8..21`) proofs, with full step-by-step case analyses and DIMACS/symmetry soundness proofs documented in [SAT_ENCODING_AND_PROOFS.md](SAT_ENCODING_AND_PROOFS.md).

### 3.1 Label-Incidence Partial-to-Full Transfers (Lean: [LabelTransfer.lean](lean/KneserCFON/LabelTransfer.lean))

Let `c : binom([n], k) -> {1, ..., q}` be a full `q`-coloring of `K(n, k)`. For each vertex `X`, fix one witnessing label `ell(X) in {1, ..., q}` appearing uniquely in `N(X)`.

- **Lemma 1.1 (Partial Erasure, `partial_of_unused_label`):** If `j in {1, ..., q}` is omitted by `ell`, replacing color `j` by `0` gives a valid partial `(q - 1)`-coloring. Hence `P(n, k) >= q => ell` is surjective.
- **Lemma 1.2 (Outside-`k`-Set Bound, `outside_k_set_bound`):** If `X_1, ..., X_q` satisfy `ell(X_j) = j` with `W = bigcup_{j=1}^q X_j`, then every `k`-subset `Y subseteq [n] \ W` has positive color `j = c(Y)` (by fullness) and satisfies `Y in N(X_j)`, so `c` is injective on `binom([n] \ W, k)`, yielding `binom(n - |W|, k) <= q`.
- **Theorem 1 (Tight Arbitrary-Surjection Union Bound and Quadratic Conditional Transfer, `tight_label_union_bound`, `partial_to_full_transfer_general`):**
  1. For `k >= 2, q >= 3` and any surjective `ell : binom([n], k) -> {1, ..., q}`, there exist `X_1, ..., X_q` realizing all `q` labels with `|W| <= (q - 1)k`.
     *Proof:* By Johnson-graph exchange induction (`johnson_adjacent_pair`), pick `X_1, X_2` with `ell(X_1) != ell(X_2)` (WLOG `1, 2`) and `|X_1 U X_2| = k + 1`, plus representatives `X_3, ..., X_q`. If `X_3` meets `U_{12} = X_1 U X_2`, then `|W| <= (k + 1 + k - 1) + (q - 3)k = (q - 1)k`. Otherwise `X_3 cap U_{12} = empty`; let `I = X_1 cap X_2` (`|I| = k - 1`), pick `w in X_3`, set `Y = I U {w}`, and replace `X_{ell(Y)}` by `Y`. In all four cases (`ell(Y) in {1}`, `{2}`, `{3}`, `>= 4`), `|W'| <= (q - 1)k`. QED.
  2. Consequently, for all `k >= 2, q >= 3` with `binom(n - (q - 1)k, k) > q`, `P(n, k) >= q => F(n, k) >= q + 1`. For `q = 2` and `binom(n - (k + 1), k) > 2`, `P(n, k) >= 2 => F(n, k) >= 3`.
  3. Setting `q = k + 1`: for **every `k >= 2`** and **every `n >= k^2 + k + 2`**, `binom(n - k^2, k) >= binom(k + 2, k) = (k + 2)(k + 1)/2 > k + 1`, so **`P(n, k) >= k + 1 => F(n, k) >= k + 2`**.
- **Theorem 2 (General-`k`, `q = 3` Divisibility Transfer, `transfer_q3_exact_general`, `transfer_q3_general_3k`):** For all `k >= 3` and `n >= 2k + 3` with `(n - 2k + 1) \nmid k` (in particular all `n >= 3k`), `P(n, k) >= 3 => F(n, k) >= 4`.
  *Proof:* Since `binom(n - (k + 2), k) >= k + 1 > 3`, no three differently labeled `k`-sets have union `<= k + 2`. Fixing any `(k - 2)`-set `S`, its extensions correspond to edges of `K_{[n] \ S}`; if all 3 labels occurred there, two incident differently labeled edges `ab, ac` plus a third-label edge `xy` (resolved via `ax` when disjoint) yield 3 labels on `<= 4` points outside `S` (`|W| <= k + 2`), contradiction. Thus each `(k - 2)`-set `S` misses a label `f(S) in {1, 2, 3}`. Since `ell` is surjective, `f` is nonconstant, so Johnson adjacency on `binom([n], k - 2)` yields `S_a, S_b` with `f(S_a) != f(S_b)` and `|T| = |S_a U S_b| = k - 1`. Every `T U {x}` (`x in [n] \ T`) must carry the unique third label `c_3`. Double-counting pairs `(x, Y)` with `x in [n] \ T`, `Y in binom([n] \ T, k)`, `c(Y) = c_3`, `x notin Y` gives `b(n - 2k + 1) = n - k + 1`, i.e., `(b - 1)(n - 2k + 1) = k`, contradicting `(n - 2k + 1) \nmid k`. QED.
- **Theorem 2b (Tier 3 Prose Proof Outside Lean: Witness-Specific Transfer, `n >= k^2 + 4`):** Assume a full `q`-coloring (`q >= 3`) exists while `P(n, k) >= q`, with `k >= 3` and `n >= 3k`. By Lemma 1.1, `ell` is surjective onto `{1, ..., q}`. The counting identity `(b - 1)(n - 2k + 1) = k` (independent of `q`) shows no `(k - 1)`-set has all extensions identically labeled, so every `(k - 2)`-set sees `>= 2` labels. If no `(k - 2)`-set saw `>= 3` labels, every `(k - 2)`-set would see exactly 2, and exchange-adjacent `(k - 2)`-sets `A, B` would share the palette of `A U B` (size `>= 2`), forcing `<= 2` labels globally by connectivity, contradicting `q >= 3`. Hence some `(k - 2)`-set sees `>= 3` labels; the 4-point edge lemma gives 3 labels on `<= k + 2` points, and adding `q - 3` arbitrary representatives gives `|W| <= (q - 2)k + 2`. For `q = 4` (`|W| <= 2k + 2`), this yields **`P(13, 3) >= 4 => F(13, 3) >= 5`** (`binom(13 - 8, 3) = 10 > 4`) and `P(n, 4) >= 4 => F(n, 4) >= 5` for `n >= 15` (`binom(15 - 10, 4) = 5 > 4`); for `q = k + 1`, `|W| <= k^2 - k + 2` yields **`P(n, k) >= k + 1 => F(n, k) >= k + 2` for all `k >= 3, n >= k^2 + 4`** (`n >= 20` at `k = 4`, distinct from `q = 4`).

### 3.2 Exact Trace Threshold, Padding, and `n >= 4k` (Lean: [TraceCounting.lean](lean/KneserCFON/TraceCounting.lean))

When `q - 1` colors are protected by two `k`-sets each (union `U`), the remaining class `C` forms an **exact trace system** on `M = [n] \ U` (`|M| = m >= k`, `s = m - k`): every `s`-subset `Y subseteq M` contains `tau(T) = T cap M` for a unique `T in C`. Distinct `T_1, T_2 in C` satisfy `|tau(T_1) U tau(T_2)| >= s + 1` (`trace_union_bound`).

- **Theorem 3 (Exact Trace Threshold, `trace_impossible_ge_2k_add_1`; known via Kreher and Rees 2001 / Tits 1964):** For every `k >= 2` and `m >= 2k + 1`, no exact trace system on `M` has `|C| >= 2`.
  *Design-theory attribution:* Replacing each trace `tau(T)` by its complement `M \ tau(T)` converts "every `(m - k)`-set contains exactly one trace" into "every `k`-set lies in exactly one block" with all block sizes `>= m - k > m/2` (a nontrivial Steiner `k`-wise balanced design, `lambda = 1`). This nonexistence bound is a special case of **Kreher and Rees (2001)** (*J. Combin. Designs* **9**(4):269-284, `doi:10.1002/jcd.1011`, maximal block size `<= v/2` for odd `t` and `<= (v - 1)/2` for even `t`), and **Tits (1964)** (*Rend. Mat.* **23**:166-184, quoted in `arXiv:0809.3117` Theorem 4(a)) covers the uniform-size case and yields a short direct count. We claim only the self-contained 10-line pigeonhole proof below and its Lean 4 formalization.
  *Independent Proof (10-line Pigeonhole, formalized in Lean):* Fix `A != B_0` in `C` with `t_A = tau(A)`, `r = |t_A| <= k`. Then `r + k >= |t_A U tau(B_0)| >= s + 1 = m - k + 1`, so `r >= m - 2k + 1 >= 2`. Pick `a in t_A`, `d = s - r + 1`, and a `(d - 1)`-subset `E subseteq M \ t_A`. Notice `|(M \ t_A) \ E| = (m - r) - (m - k - r) = k` exactly; write `(M \ t_A) \ E = {x_1, ..., x_k}`. For each `i in {1, ..., k}`, `S_i = (t_A \ {a}) U E U {x_i}` has size `s` and omits `a`, so it contains `tau(B_i)` for some `B_i != A`. By `|t_A U tau(B_i)| >= s + 1`, we have `|tau(B_i) \ t_A| >= d`, forcing `tau(B_i) \ t_A = E U {x_i}` (so `B_1, ..., B_k` are pairwise distinct). Then `|tau(B_i) cap t_A| <= k - d = (2k - m) + r - 1 <= r - 2`, leaving some missing point `m_i in (t_A \ {a}) \ tau(B_i)`. Since `|t_A \ {a}| = r - 1 <= k - 1 < k`, pigeonhole gives `i != j` with `m_i = m_j`. Then `Y = (t_A \ {a, m_i}) U E U {x_i, x_j}` has size `s` and contains both `tau(B_i)` and `tau(B_j)`, contradiction. QED.
- **Lemma 3.2 (`adjacent_s_set_trace_union`):** For `m >= k + 1`, `|C| >= 2`, there exist distinct `T_1, T_2 in C` with `|tau(T_1) U tau(T_2)| <= max(k, m - k + 1)`.
- **Lemma 4.1 (`padding_every_class_ge_two`):** For `1 <= q <= k` and `n >= (2q - 1)k`, iterative singleton hitting (preserving `|S| + r <= q`, `r <= q - 1`) forces every color class in a partial `q`-coloring to have size `>= 2`.
- **Theorem 4 (`partial_lower_q2_4k`):** For all `k >= 2` and `n >= 4k`, `P(n, k) >= 3`. (At `n >= 4k + 1`, protect one pair leaving `m >= 2k + 1`; at `n = 4k`, Theorem 3 forces both classes to be matchings, giving `<= k` disjoint nonempty traces on `2k` points, which can be hit by `<= k` points leaving an uncovered `k`-set.)

### 3.3 Swap-Loss Inequality and Padding-Barrier Thresholds (`k >= 4`, Lean: [TraceCounting.lean](lean/KneserCFON/TraceCounting.lean))

Minimize `|U|` over all `(q - 1)`-color protected pair unions (`Delta = 2k(q - 1) - |U| >= 0`), leaving `M = [n] \ U` and omitted class `C`.

- **Lemma 5.1 (`swap_loss_inequality`):** Swapping each protected color `i` with `{T_1, T_2} subseteq C` and summing over all `q - 1` protected colors yields
  $$(q - 1)|T_1 \cap T_2| + (q - 2)|(T_1 \cup T_2) \cap U| \le 2\Delta.$$
- **Theorem 5 (`partial_lower_swap_loss_general`, `partial_lower_padding_barrier_k_ge_5`, `full_lower_padding_barrier_k_ge_5`):** For `3 <= q <= k` and `n >= (2q - 1)k`: Theorem 3 forces `m <= 2k` (hence `Delta <= 2qk - n`). Moreover `Delta >= 1` (if `Delta = 0`, then the swap-loss bound is `2 Delta = 0`, whereas `k <= m = n - 2k(q - 1) <= 2k` forces a pair with total loss `|T_1 cap T_2| + |(T_1 U T_2) cap U| >= k - 1 >= 1` -- directly at `m = k` or via Lemma 3.2 at `k + 1 <= m <= 2k` -- contradicting `0`). Hence `k + 1 <= m <= 2k`, and Lemma 3.2 gives total loss `|T_1 cap T_2| + |(T_1 U T_2) cap U| >= k - 1`, yielding `(k - 1)(q - 2) <= 2(2qk - n)`. Setting `q = k >= 5` and `n >= 2k^2 - k` gives `2(2k^2 - n) <= 2k < (k - 1)(k - 2)` (since `k(k - 5) + 2 >= 2`), proving **`P(n, k) = k + 1` and `F(n, k) = k + 2` for all `k >= 5, n >= 2k^2 - k`**.
- **Theorem 6 (`K(n, 4)` Thresholds, `m8_k4_trace_impossible_of_inter_le_2`, `partial_lower_k4_n28`, `full_lower_k4_n28`, `partial_lower_k4_n22`, `full_lower_k4_n22`):**
  - At `m = 8, k = 4`, no exact trace system with `|C| >= 2` and `|T_1 cap T_2| <= 2` exists (`|C_0| = |C_1| = 0`, `|C_2| <= 1`, `|C_4| <= 56/4 = 14`, `|C_3| <= 9` or `<= 5` with a pair trace, covering at most `max(59, 54) < 70`).
  - For `q = 4, n >= 30`, Theorem 5 applies directly (`4 < 6`). At `n in {28, 29}`, `m <= 7` gives `Delta <= 3` and loss `>= 4 => 8 <= 2 Delta <= 6`, while `m = 8` gives `Delta <= 4 => 3|T_1 cap T_2| <= 8 => |T_1 cap T_2| <= 2`, contradicting `m = 8`. Thus **`P(n, 4) = 5` and `F(n, 4) = 6` for all `n >= 28`** (improving the routine quadratic full baseline `44` by `16` and the 2024 partial threshold `36` by `8`).
  - Similarly at `q = 3`: Theorem 5 gives `n >= 23`, and `n = 22` (`m = 7` or `m = 8` with `2|T_1 cap T_2| <= 4 => |T_1 cap T_2| <= 2`) yields **`P(n, 4) >= 4` and `F(n, 4) >= 5` for all `n >= 22`**.

### 3.4 Tier 3 Prose Proof Extension (Outside Lean): One Step Beyond the Padding Barrier (`n >= 2k^2 - k - 1`, `k >= 5`)

Fix `q = k >= 5` and `n = 2k^2 - k - 1`. Suppose a partial `k`-coloring exists.
1. *Every class has size `>= 2`:* Run singleton elimination, yielding `h = |S|` and `r <= k - 1` surviving classes with `h + r <= k`. If `r <= k - 2`, padding succeeds (`n >= 2k(k - 2) + k`). Otherwise `r = k - 1, h <= 1`. If any protected choice of 2 survivors per live class has union `<= 2k(k - 1) - 1`, padding still succeeds (`n - |W| >= k`). Otherwise all surviving sets are mutually disjoint; since `n < (2(k - 1) + 1)k`, every live class has exactly 2 survivors. Hitting both members of one live class with 2 fresh points yields `h + 2 <= 3 <= k` chosen points and `k - 2` live pairs disjoint from them, so padding succeeds. Contradiction.
2. *Swap-loss at `n = 2k^2 - k - 1`:* Minimize `|U|`; `m = k - 1 + Delta`. If `Delta <= 1`, `m <= k` and any omitted pair loses `>= k`, contradicting `(k - 2)k > 2 Delta`. Thus `m >= k + 1`, so `m <= 2k` (`Delta <= k + 1`) and `(k - 1)(k - 2) <= 2 Delta <= 2(k + 1)`. For `k >= 6`, `(k - 1)(k - 2) - 2(k + 1) = k(k - 5) > 0`, contradiction.
3. *Boundary `k = 5, n = 44`:* Equality forces `Delta = 6, m = 10, s = 5`, and any trace pair with union `6` has loss `4`, so `4I + 3(4 - I) <= 12 => I = 0` (disjoint traces). Pick any two distinct members of `C` and let `A` be the larger of their two traces; since their union has size `>= 6`, we have `|A| = r >= 3`. Fix `a in A` and `E` of size `5 - r` outside `A`. For each of the 5 remaining points `x`, `(A \ {a}) U E U {x}` forces a trace `tau(B_x)` with `|A U tau(B_x)| = 6`, hence disjoint from `A` and equal to `E U {x}`. Two distinct `x` give traces with union `7 - r <= 4 < 6`, contradiction.

### 3.5 Complete `K(n, 3)` Closure (`n = 6..17`, Tier 2 SAT/LRAT + Tier 3 Combinatorics)

Full proofs, generators, and symmetry-breaking soundness proofs appear in [SAT_ENCODING_AND_PROOFS.md](SAT_ENCODING_AND_PROOFS.md):
- **One-color exclusion (`n > 2k`, credited to Shrey Shah, `one-color-general.tex`, Tier 3):** The disjointness matrix `M(n, k)` has trivial kernel for `n >= 2k` (induction on `k` via exchange differences `w(T U {j}) - w(T U {i})` + Johnson connectivity), so `M(n, k) v = 1` has unique real solution `1 / binom(n - k, k)`, nonintegral for `n > 2k`.
- **`n = 7, 8` (`F = 3`) and `n = 9..12` (`P = 3, F = 4`):** Full 2-color exclusions `f7k3`, `f8k3` and partial 2-color exclusions `p9k3r*..p12k3r*` are Tier 2 LRAT-certified. At `n = 12`, [witnesses/p12_k3.txt](witnesses/p12_k3.txt) specifies 10 colored triples (`C_1 = {7, 25, 266, 3584}`, `C_2 = {11, 224}`, `C_3 = {276, 608, 1184, 2240}`), verified exhaustively across all 220 vertices (116 with 1 witness, 104 with 2).
- **`n = 13, 14, 15` (`P = 4, F = 5`, Tier 2 + Tier 3):** Every class has size `>= 2` (Tier 3: hitting a singleton leaves `h = 2` on `n - 1 >= 12` points, contradicting `m >= 6, h = 2`). The 18 Tier 2 trace LRATs (`t9d3..t10d6`) exclude all 10-point trace configurations and every 9-point configuration except `(m = 9, d = 3, a = 0, b = 3)`, which forces a companion triple inside the protected union and all other members of its color outside.
  - At `n = 14`, a nonlinear pair leaves 10 points (excluded) and a linear intersecting pair leaves 9 points (impossible since the third linear class cannot cover 6 points); the all-matching case is excluded by Tier 2 LRAT `s14r0d0`.
  - At `n = 13`, the all-matching case (`s13r0d0`) and linear non-matching cases (`s13r1d3..6`, `3 <= d <= 6`) are Tier 2 LRAT-certified (5 direct certificates). In the nonlinear case (Tier 3), every union-4 pair `D` has a companion triple inside `D` whose remaining class members avoid `D`; protecting `D` and one outside companion-color triple leaves a 6-set `Q` where the third color `B` must have a perfect matching of 3 pair traces. Every 4-set `E` formed by one matched pair `ij` and one point from each other matched pair contains two `B`-triples, forcing a companion containing `ij` (`>= 2` per pair, hence `>= 6` distinct companions inside `Q`), whereas companions of the same color must be disjoint (`<= 2` per other color, total `<= 4 < 6`), contradiction.
  - Purely combinatorial Tier 3 exclusion for `n >= 16`: any nonlinear pair leaves `>= 12` points (forcing pair unions `>= m - 6 >= 6` in the two remaining colors, impossible by the 6-point linear obstruction at `12` and exceeding `6` above `12`); with all classes linear, swap-loss at `n = 16, 17` gives `m <= 6, Delta <= 2` (`m <= 5` contradicts loss `>= 3`, `m = 6` fails the 6-point linear obstruction), and Tier 1 Lean `partial_lower_swap_loss_general` covers `n >= 18`.
  - Transfer to `F(n, 3) = 5` follows for `n >= 14` by Tier 1 Lean `transfer_k3_n14` (inheriting the partial antecedent for `n = 14..17` and unconditional for `n >= 18`) and for `n = 13` by Tier 3 Theorem 2b (`|W| <= 2k + 2 = 8`, `binom(13 - 8, 3) = 10 > 4`).

### 3.6 `K(n, 4)` Small Exact Values (`n = 8..12`) and `P(n, 4) >= 4` (`n = 20, 21`, Tier 2 + Tier 3)

Full proof details for every case split appear in [SAT_ENCODING_AND_PROOFS.md](SAT_ENCODING_AND_PROOFS.md):
- **`n = 9, 10` (`P = 2, F = 3`):** Tier 2 witnesses `p9_k4.txt`, `p10_k4.txt` + full 2-color LRATs `f9k4`, `f10k4` (plus Tier 1 `transfer_k4_q2` at `n = 10`).
- **`n = 11, 12` (`P = 3, F = 4`) and `n = 13..15` (`P >= 3`):**
  - Tier 3 hitting-set exclusions: no 2-point hitting set exists for `n >= 11` (restricting `n - 2 >= 9` points down to 9 points projects 4-sets to traces with pair unions `>= 8`, forcing `<= 2` disjoint 4-traces covering `<= 20 < 36` pairs), and no 3-point hitting set exists for `n >= 12` (`n - 3 >= 9` points for `h = 1`), forcing `>= 4` members per class for `n >= 12`.
  - Tier 2 partial 2-color LRATs (`p11k4r0..1`, `q11r2..3`, `q12r1..3`, `q13r1..3`) plus Tier 3 matching size `16 > n` and single-trace obstructions (`m = 9, 8, 7`) establish `P(n, 4) >= 3` for `n = 11..15` (and Tier 1 Lean `partial_k4_q2_n16` covers `n >= 16`).
  - **Exceptional full case `F(11, 4) >= 4` (Tier 3):** Every pair `L` misses a label; assigning a missing label yields a 2-coloring (red/blue) of `K_11` where mixed triangles force the third label `C`. For any pair `L`, the set `H` of `C`-forcing points satisfies `|H| <= 5` (via complementary 4-set partitions `T, U`), forcing a mixed vertex to have 5 red and 5 blue clique neighbors with a constant `5 x 5` cross-edge matrix, hence a red 6-clique `R` and blue 5-set `S`. Every `{r} U S_3` has label red, giving `a_s(r) + a_t(r) + e_{st}(r) = 1`; disjoint supports of `a_s` (size `>= 3` in `R`) force at least 3 vanishing `a_s`, so for two such `s, t`, `sum_{r in R} e_{st}(r) = 6`, contradicting `4 | 6`.
- **`P(n, 4) >= 4` at `n = 20, 21` (Tier 3; Lean covers `n >= 22`):** No 2-point hitting set exists (`>= 3` members per class; disjoint if size 3). No pair can leave `>= 14` points (`e = 6` fails at `m = 8`; `e = 7` has traces linear on the 14-point ambient set `M` together with original disjointness for size-3 classes, failing the 7-point obstruction; `e = 8` forces two 3-matchings whose empty-trace overlap contradicts `|C_1| = 4`). At `n = 20, 21` this eliminates union-7 pairs (by `ceil(44/9) = 5 >= 3` overlap double-counting) and all-matching configurations. Tier 1 conditional Lean `transfer_k4_q4` (`n >= 17`, inheriting the Tier 3 partial lower bound) gives `F(n, 4) >= 5` at `n = 20, 21`, and unconditional Tier 1 Lean `partial_lower_k4_n22` / `full_lower_k4_n22` covers all `n >= 22`.

---

## 4. Verification, Formalization, and Reproducibility

### 4.1 Toolchain Versions Tested

All verification scripts and builds were tested in a clean temporary copy exported via `git archive` with:
- **Lean / Lake:** Lean `4.37.1` (`commit 6be762c4573d467cf3159beda61a8e74cc269a36`), Lake `5.0.0-src+6be762c`, `leanchecker --fresh`
- **Python:** Python `3.9.6` (run with `-O`)
- **C++20 compiler:** Apple Clang `21.0.0` (`-std=c++20 -O3 -DNDEBUG`)
- **SAT solver (for optional LRAT regeneration):** CaDiCaL `3.1.1` (configurable `CADICAL_INCLUDE` / `CADICAL_LIB` / `CADICAL`)

### 4.2 Frozen Verifier ([verifier/verifier_frozen.py](verifier/verifier_frozen.py))

- SHA-256: `da91d83317c9047f1b37e91c67c716918da70780e49ba56517b52cc3b2210b64` (pinned in [verifier/verifier_frozen.sha256](verifier/verifier_frozen.sha256)).
- Static inspection: `0` Python AST `Assert` nodes (all checks raise `VerificationError` explicitly). We report these measured properties factually rather than inferring universal optimization safety solely from the absence of `assert`.
- Self-test (`python3 -O verifier/verifier_frozen.py --self-test`): 4/4 positive controls pass, 16/16 hostile negative controls rejected.

### 4.3 Pure `Init`-Only Lean 4.37.1 Project ([lean/](lean/))

- Toolchain: `leanprover/lean4:v4.37.1`, `lakefile.toml` with zero external packages (`lake-manifest.json` has `packages: []`).
- Modules (`5,336` lines across the 5 core modules; `5,342` lines including the 6-line root [lean/KneserCFON.lean](lean/KneserCFON.lean)):
  - [lean/KneserCFON/Basic.lean](lean/KneserCFON/Basic.lean)
  - [lean/KneserCFON/LabelTransfer.lean](lean/KneserCFON/LabelTransfer.lean)
  - [lean/KneserCFON/TraceCounting.lean](lean/KneserCFON/TraceCounting.lean)
  - [lean/KneserCFON/WitnessChecker.lean](lean/KneserCFON/WitnessChecker.lean)
  - [lean/KneserCFON/AxiomsCheck.lean](lean/KneserCFON/AxiomsCheck.lean)
- **Axiom and kernel audit:**
  - `cd lean && lake clean && lake build`: exit 0, 15/15 jobs, 0 errors, 0 warnings.
  - `lake env leanchecker --fresh KneserCFON`: exit 0 (independent kernel replay from `.olean` files).
  - Default Lake target (`AxiomsCheck.lean`): **46 main theorems**, each depending strictly on `[propext, Classical.choice, Quot.sound]`.
  - Separate regression checks (`WitnessChecker.lean`): **5 typed Boolean regression statements** (`parity_reject_full_dup`, `parity_reject_full_bad_popcount`, `parity_reject_full_oob_mask`, `parity_accept_sparse_explicit_zero`, `parity_reject_out_of_domain`), each depending strictly on `[propext, Classical.choice]`.
  - Zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`, zero custom axioms.
  - Scope of Lean checkers: `sound_checkSparsePartialCFON` and `sound_checkFullCFON` prove soundness of the typed Lean checkers over `1 <= k, 2k <= n, 1 <= q`, and the 5 `parity_*` theorems verify 5 edge cases; they do not formalize a universal cross-language equivalence with the Python text parser and upper caps (`k <= 6, n <= 26, q <= 16`) in `verifier_frozen.py`.

### 4.4 Witnesses, Reproducible CNFs, Pure-RUP LRAT Certificates, and Hostile Controls

- **56/56 witnesses** ([witnesses/](witnesses/)): exhaustively verified across all 49,146 open neighborhoods and 41,954,300 directed neighbor incidences by `python3 -O verifier/verifier_frozen.py`.
- **50/50 DIMACS CNFs** ([proofs/](proofs/), 12,513,645 total clauses): regenerated portably from [scripts/search.cpp](scripts/search.cpp), [scripts/two.cpp](scripts/two.cpp), [scripts/tri.cpp](scripts/tri.cpp), and [scripts/trace.py](scripts/trace.py) via [scripts/reproduce.py](scripts/reproduce.py). Both **exact clause-multiset equality** (sorted literal vectors preserving signs and multiplicity, independent of generator byte ordering) and **byte-for-byte identity** against all 50 archived `.cnf.gz` files are verified.
- **50/50 pure-RUP LRAT refutations** (2,457,140 RUP additions, 245,241,828 checked positive hints, 0 deletions, 0 RAT steps, 50/50 terminal empty clauses): 49 proofs stored directly as `proofs/*.lrat.gz` (all `< 50 MB`), and `q11r2.lrat.gz` (130 MB) stored losslessly in 4 chunks `proofs/q11r2.lrat.gz.part00..part03` (`<= 35 MB` each) that reassemble bit-for-bit to SHA-256 `29703332516a30092ee79ec7d896d44670a24b04d716e7c70c65a24d841cf288`. Regenerating fresh LRAT proofs via [scripts/certify.sh](scripts/certify.sh) or [scripts/trimmed.sh](scripts/trimmed.sh) depends on the local CaDiCaL version and flags (so fresh solver output need not match the archived LRAT byte-for-byte), whereas `verifier_frozen.py` certifies any valid pure-RUP stream independently.
- **44/44 hostile negative controls** ([scripts/check_hostile_controls.py](scripts/check_hostile_controls.py)): 14 witness perturbations, 7 CNF perturbations, 13 LRAT perturbations, and 10 Lean negative type/decide checks all cleanly rejected (alongside positive controls).
- **One-command end-to-end replay:** Run `./run.sh` (see [run.sh](run.sh)) to verify `SHA256SUMS.txt`, build and kernel-check Lean 4, check analytical inequalities, regenerate and verify all 50 CNFs, replay all 56 witnesses and 50 LRAT refutations, and run all 44 hostile controls.

---

## 5. Bibliography

1. Sriram Bhyravarapu and Subrahmanyam Kalyanasundaram, *Conflict-Free Coloring on Open Neighborhoods*, `arXiv:1910.00863` (2019). (Section 5: Lemma 18, Footnote 3, Theorem 19 -- proof of Theorem 19 credited to Rogers Mathew in Acknowledgments; Section 6: Discussion.)
2. Sriram Bhyravarapu, Tim A. Hartmann, Hung P. Hoang, Subrahmanyam Kalyanasundaram, and I. Vinod Reddy, *Conflict-Free Coloring: Graphs of Bounded Clique-Width and Intersection Graphs*, *Algorithmica* 86(7), 2250-2288 (2024), `doi:10.1007/s00453-024-01227-2`; preprint `arXiv:2105.08693` v4 (2024). (Remark 3; Section 8: Theorem 35, Lemma 36, Lemma 37, and Conjecture `P(n, k) = k + 1` for all `n >= 2k + 1`.)
3. Shrey Shah, *CFON* Colorings of Kneser Graphs*, GitHub repository `shrey-u-shah/CFON-Coloring-of-Kneser-Graphs`, commit `68d3d91465e1499faa9861a11a17c5ef3615f567` (results table dated 3 October 2026, last push 28 November 2026; includes `one-color-general.tex` and first disproof of the 2024 conjecture).
4. Donald L. Kreher and Rolf S. Rees, *A hole-size bound for incomplete t-wise balanced designs*, *Journal of Combinatorial Designs* **9**(4), 269-284 (2001), `doi:10.1002/jcd.1011`.
5. Jacques Tits, *Sur les systemes de Steiner associes aux trois "grands" groupes de Mathieu*, *Rendiconti di Matematica e delle sue Applicazioni* (5) **23**, 166-184 (1964) (as cited in Michael Huber, *Steiner t-designs for large t*, `arXiv:0809.3117`, Theorem 4(a)).
6. Wayde Lyle, *Injective and 2-Distance Coloring Records on Kneser Graphs and Cycle Powers: Exact Values for K(10, 4) and K(13, 5) and New Upper Bounds for K(12, 5), K(13, 6), and C_5^4*, Zenodo, `doi:10.5281/zenodo.25789968` (2026) (distinct invariant: at most one occurrence of each color per neighborhood).
