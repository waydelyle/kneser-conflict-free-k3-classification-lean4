# Conflict-Free Open-Neighborhood Colorings of Kneser Graphs: Complete Classification of K(n, 3), Improved Quadratic Thresholds for K(n, 4) and General K(n, k), and Lean 4 Formalization

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

This repository provides a complete exact classification of unrestricted open-neighborhood conflict-free colorings for all Kneser graphs `K(n, 3)` (`n >= 6`), exact values and narrowed intervals for `K(n, 4)`, improved quadratic asymptotic thresholds `n >= 2k^2 - k` (`k >= 4`) verified in pure `Init`-only Lean 4.37.1, 56 machine-verified coloring witnesses, and 50 independently replayable pure-RUP LRAT unsatisfiability certificates.

**Scope note:** Unrestricted CFON/CFON* does not require proper coloring and is distinct from proper conflict-free coloring (which requires at least `chi(K(n, k)) = n - 2k + 2` colors), odd coloring/independence, and injective/2-distance coloring (`doi:10.5281/zenodo.25789968`). All literature comparisons are dated and scoped to the venues surveyed as of 2026-12-30 ([PRIOR_ART.md](PRIOR_ART.md)).

## Key Results

1. **Complete `K(n, 3)` classification (`n >= 6`, zero open values):**
   - `n = 6`: `P(6, 3) = F(6, 3) = 1`
   - `n = 7, 8`: `P(n, 3) = 2`, `F(n, 3) = 3`
   - `n = 9, 10, 11, 12`: `P(n, 3) = 3`, `F(n, 3) = 4` (new 10-triple witness [witnesses/p12_k3.txt](witnesses/p12_k3.txt) at `n = 12`)
   - `n >= 13`: `P(n, 3) = 4`, `F(n, 3) = 5` (exact sharp asymptotic cutoff, resolving the Section 8 conjecture of Bhyravarapu et al. 2024 for `k = 3`: `P(n, 3) = 4` holds iff `n >= 13`).
2. **Improved quadratic thresholds for `K(n, 4)` and general `K(n, k)` (Lean 4 kernel-verified):**
   - For every `k >= 4` and every `n >= 2k^2 - k`, `P(n, k) = k + 1` and `F(n, k) = k + 2`.
   - This lowers the published *Algorithmica* 2024 partial threshold `2k^2 + k` by `2k` and lowers the routine quadratic repair `2k^2 + 3k` of Bhyravarapu and Kalyanasundaram (2019, Theorem 19; proof credited to Rogers Mathew) by `4k` (e.g., `44 -> 28` at `k = 4`, `65 -> 45` at `k = 5`).
   - A Tier 3 prose proof outside Lean pushes the sufficient threshold one further point to `n >= 2k^2 - k - 1` for every `k >= 5`.
3. **Exact values and narrowed intervals for `K(n, 4)`:**
   - Exact: `n = 8` (`P = F = 1`), `n = 9, 10` (`P = 2, F = 3`), `n = 11, 12` (`P = 3, F = 4`), and all `n >= 28` (`P = 5, F = 6`).
   - New counterexamples to the 2024 conjecture `P(n, 4) = 5` for every `n = 9..18` (verified 4-color partial witnesses [witnesses/p13_k4.txt](witnesses/p13_k4.txt) through [witnesses/p18_k4.txt](witnesses/p18_k4.txt), extending Shrey Shah's first disproof on 7 pairs for `k = 2, 3`).
   - Narrowed intervals on `n = 13..27`: `P in [3, 4], F in [4, 5]` (`n = 13..18`); `P in [3, 5], F in [4, 6]` (`n = 19`); `P in [4, 5], F in [5, 6]` (`n = 20..27`).
4. **Pure `Init`-only Lean 4.37.1 formalization ([lean/](lean/)):**
   - Zero Mathlib, zero external packages, zero `sorry`, zero `native_decide`.
   - 46 main theorems checked by default in `AxiomsCheck.lean` (`[propext, Classical.choice, Quot.sound]` only) plus 5 typed checker regressions in `WitnessChecker.lean` (`[propext, Classical.choice]` only), replayed independently by `lake env leanchecker --fresh`.
   - Includes a self-contained 10-line pigeonhole formalization (`trace_impossible_ge_2k_add_1`) of the `m >= 2k + 1` exact-trace bound (equivalent by complementation to Kreher and Rees 2001 / Tits 1964 for Steiner `k`-wise balanced designs).

![Classification and narrowed intervals for K(n,3) and K(n,4)](figures/kneser_cfon_classification.png)

![Asymptotic threshold comparison for k = 3..8](figures/kneser_cfon_thresholds.png)

## Repository Layout

| Path | Description |
|---|---|
| [FINAL_REPORT.md](FINAL_REPORT.md) | Complete mathematical report, proof-tier tables, analytical proofs, and bibliography |
| [SAT_ENCODING_AND_PROOFS.md](SAT_ENCODING_AND_PROOFS.md) | Detailed finite combinatorial proofs (`K(n, 3)`, `F(11, 4) >= 4`, `K(n, 4)`) and DIMACS/symmetry soundness proofs |
| [PRIOR_ART.md](PRIOR_ART.md) | Literature calibration, routine `2k^2 + 3k` baseline, design-theory attribution, and 2026-12-30 venue sweep |
| [lean/](lean/) | Pure `Init`-only Lean 4.37.1 formalization (`Basic`, `LabelTransfer`, `TraceCounting`, `WitnessChecker`, `AxiomsCheck`) |
| [verifier/verifier_frozen.py](verifier/verifier_frozen.py) | Standalone Python verifier (0 AST `Assert` nodes, SHA-256 pinned in [verifier/verifier_frozen.sha256](verifier/verifier_frozen.sha256)) |
| [witnesses/](witnesses/) | 56 verified sparse partial and full CFON coloring witnesses (`*.txt`) |
| [proofs/](proofs/) | 50 compressed DIMACS CNFs (`*.cnf.gz`) and 50 pure-RUP LRAT proofs (`*.lrat.gz`; `q11r2.lrat.gz` losslessly split into 4 parts `< 35 MB` each) |
| [scripts/](scripts/) | Portable CNF/LRAT regeneration, audit, analytical bound checks, hostile negative controls, and figure generation |
| [figures/](figures/) | Publication PNG figures generated by [scripts/make_figures.py](scripts/make_figures.py) |
| [run.sh](run.sh) | One-command end-to-end verification script |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 checksums for every tracked file in the repository |

## Quick Start (Full End-to-End Verification)

Tested on Lean `4.37.1`, Lake `5.0.0`, Python `3.9.6`, Apple Clang `21.0.0`, and CaDiCaL `3.1.1`:

```sh
./run.sh
```

`run.sh` performs all of the following in sequence (writing build intermediates to temporary directories or cleaning up `.lake` only inside `lean/`):
1. Verifies `SHA256SUMS.txt` and `verifier/verifier_frozen.sha256`.
2. Cold-builds `lean/` (`lake clean && lake build`), runs `lake env leanchecker --fresh KneserCFON`, and audits axioms for all 46 main theorems and 5 parity regressions.
3. Runs `python3 -O verifier/verifier_frozen.py --self-test` (4/4 positive, 16/16 negative).
4. Runs `python3 -O scripts/verify_analytical_bounds.py` (routine `2k^2 + 3k` baseline, transfers, swap-loss algebra, `m = 8` counting).
5. Runs `python3 -O scripts/reproduce.py` (regenerates all 50 CNFs from C++/Python sources into a temp dir and checks both exact clause-multiset and byte-for-byte identity).
6. Runs `python3 -O scripts/audit.py` (exhaustively checks all 56 witnesses and replays all 50 pure-RUP LRAT proofs, reassembling `q11r2.lrat.gz` in a temp dir and checking its SHA-256).
7. Runs `python3 -O scripts/check_hostile_controls.py` (44/44 hostile witness, CNF, LRAT, and Lean negative controls rejected).

## Citation and License

Licensed under the MIT License ([LICENSE](LICENSE)). Citation metadata is provided in [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json).
