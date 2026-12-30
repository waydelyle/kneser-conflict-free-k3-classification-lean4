# Finite Combinatorial Proofs, SAT Encodings, and Symmetry-Breaking Audit

This companion document provides the full step-by-step finite combinatorial proofs (Tier 3) and exact DIMACS CNF / symmetry-breaking soundness proofs for the 50 pure-RUP LRAT certificates (Tier 2) summarized in [FINAL_REPORT.md](FINAL_REPORT.md).

---

## 1. Summary of Finite Classification and Bounds

A vertex of `K(n, k)` is a `k`-subset of `[n] = {0, ..., n - 1}`. Two vertices are adjacent iff they are disjoint. Every vertex needs at least one positive color appearing **exactly once** among its neighbors. Partial CFON* (`P(n, k)`) allows color `0` (uncolored, never witnesses); full CFON (`F(n, k)`) forbids color `0`. No properness condition applies, and no step assumes monotonicity in `n`.

- For `K(n, 3)`, all integers `n >= 6` are completely settled (see Master Table 1 in [FINAL_REPORT.md](FINAL_REPORT.md)): `P = F = 1` at `n = 6`; `P = 2, F = 3` at `n = 7, 8`; `P = 3, F = 4` at `n = 9..12`; and `P = 4, F = 5` for all `n >= 13`.
- For `K(n, 4)`, exact values are settled for `n = 8..12` and all `n >= 28` (superseding the standard `n >= 36` padding bound via the Lean 4 Padding-Barrier Theorem `partial_lower_k4_n28` and `full_lower_k4_n28`), with narrowed open intervals on `n = 13..27` (`P in [3, 4], F in [4, 5]` on `n = 13..18`; `P in [3, 5], F in [4, 6]` at `n = 19`; `P in [4, 5], F in [5, 6]` on `n = 20..27`; see Master Table 2 in [FINAL_REPORT.md](FINAL_REPORT.md)).

---

## 2. Witnesses and Search Methodology

The 56 sparse witness files in [witnesses/](witnesses/) use integer bitmasks, bit `0` first. Filenames use `p` (partial) or `f` (full), followed by `n` and `_k3.txt` or `_k4.txt`. Files with an `_alt` suffix are alternative valid solutions; `p12_k4_q4.txt` and `f12_k4_q5.txt` retain earlier weaker witnesses at `n = 12, k = 4`.

- At `n = 2k`, every vertex has a unique disjoint complement, so a single color suffices (`P = F = 1`), and zero colors are impossible by definition.
- For `n >= 2k + 1`, replacing every `0` in a partial `q`-coloring by color `q + 1` gives a full `(q + 1)`-coloring (Remark 3 of Bhyravarapu et al., 2024).
- The general upper bound (Lemma 36 of Bhyravarapu et al., 2024) colors every `k`-subset inside `[2k]` by `max(T) - (k - 1)` (using `1`-based ground indices), leaving all other vertices uncolored; the `k` least points of `[2k]` outside any test vertex form its unique disjoint witness of that color, giving `P(n, k) <= k + 1` and `F(n, k) <= k + 2`.

For `n = 12, k = 3`, the new 10-triple partial 3-coloring in [witnesses/p12_k3.txt](witnesses/p12_k3.txt) has positive bitmasks:

```text
Color 1:  7, 25, 266, 3584
Color 2:  11, 224
Color 3:  276, 608, 1184, 2240
```

Across all `binom(12, 3) = 220` vertices, 116 open neighborhoods have 1 witnessing color and 104 have 2. Four-set witnesses for `n = 9..18` were found via simulated annealing using [scripts/walk.cpp](scripts/walk.cpp) and [scripts/long.cpp](scripts/long.cpp) (each move adds, drops, or swaps a colored 4-set while tracking open-neighborhood singleton counts). Local search failures are never used as lower bounds.

---

## 3. Elementary Lower Bounds and the Exceptional Case `K(11, 4)` (Tier 3)

### 3.1 One-Color Exclusion for `n > 2k` (Credited to Shrey Shah)

Following Shrey Shah (`one-color-general.tex` in `shrey-u-shah/CFON-Coloring-of-Kneser-Graphs`), the disjointness matrix `M(n, k)` on `k`-sets has trivial kernel for `n >= 2k`. Indeed, if real weights sum to zero over all `k`-sets disjoint from each `k`-set, subtract the equations for two test sets differing only in points `i` and `j`. On the remaining `n - 2` points, the differences `w(T U {i}) - w(T U {j})` satisfy the same homogeneous system for `(k - 1)`-sets `T`. By induction from `k = 0`, all exchange differences vanish; Johnson connectivity forces constant weights, hence zero. Therefore `M(n, k) v = 1` has the unique real solution `v_T = 1 / binom(n - k, k)`, which is nonintegral for `n > 2k`. This rules out `P(n, k) = 1` for every `n > 2k`.

### 3.2 Label-Incidence Structure and Divisibility Obstruction

In a full `q`-coloring where `P(n, k) >= q`, fixing one witnessing label `ell(X) in {1, ..., q}` per vertex yields a surjective map (otherwise erasing an unused color gives a partial `(q - 1)`-coloring). Any `q` representatives with union `W` allow at most `q` `k`-sets in `[n] \ W` (Lemma 1.2).

For `n > 3k - 1` (more generally `(n - 2k + 1) \nmid k`), no fixed `(k - 1)`-set `T` can have all its extensions `T U {x}` identically labeled: if `b` vertices of that color avoid `T`, double-counting pairs `(x, Y)` with `x in [n] \ T`, `Y subseteq [n] \ (T U {x})`, `c(Y) = c_3` gives `b(n - 2k + 1) = n - k + 1`, equivalently `(b - 1)(n - 2k + 1) = k`. For `q = 3` and `k = 4, n = 11`, the divisor `n - 2k + 1 = 4` divides `k = 4` (permitting `b = 2`), so the general `q = 3` transfer (`transfer_q3_exact_general`) starts at `n = 12` and `n = 11` requires the separate proof below.

### 3.3 The Exceptional Full Case `F(11, 4) >= 4` (Tier 3)

Suppose three full colors suffice on `K(11, 4)`. By Section 5.2 below (`P(11, 4) >= 3`), all three witness labels occur. No six points can support all three labels, since the other five support `binom(5, 4) = 5 > 3` four-sets. By the 4-point edge lemma (Section 3.1 of [FINAL_REPORT.md](FINAL_REPORT.md)), each fixed pair `L` sees at most two labels on its extensions. Assign each pair `L` one missing label as its edge color in `K_11`.

No four points can span edges of all three colors, because their 4-set would have no admissible label. By the 4-point edge lemma again, at most two edge colors occur (and not just one, which would be absent as a label everywhere). Call them red and blue, and call the third label `C`. Every mixed triangle (having both a red and a blue edge) forces all of its 4-set extensions to carry label `C`.

Fix any pair `L`. Let `H` be the set of points `x notin L` such that every extension of `L U {x}` carries label `C`. For each `x in H`, the counting identity gives `b = 2`, so the two `C`-colored 4-sets avoiding `L U {x}` partition the remaining 8 points into two disjoint 4-blocks `T, U`. If a second point `y in H` lies in `T`, then the partition for `y` retains `U` and replaces `y` by `x` in `T`, giving `(T \ {y}) U {x}`. No `z in U` can lie in `H`, because `T` and `(T \ {y}) U {x}` both avoid `L U {z}` yet overlap. Therefore `|H| <= 5`, and at equality `H = T U {x}`, every 4-subset of `H` is `C`-colored, and `U` is `C`-colored.

Pick a mixed vertex `v` incident to both red and blue edges. Each edge through `v` belongs to at most 5 mixed triangles by the `|H| <= 5` bound, forcing `v` to have exactly 5 red neighbors and 5 blue neighbors. Because the bound is saturated, the 5 red neighbors form a red clique and the 5 blue neighbors form a blue clique. For any blue neighbor `w` of `v`, either all edges from `w` to the red group are blue, or `w` is mixed and already has 5 blue neighbors (the blue clique plus `v`) so all edges from `w` to the red group are red. By symmetry each column of the `5 x 5` cross-edge matrix is also constant, so all cross edges have the same color. Renaming red/blue if necessary, `K_11` consists of a red 6-clique `R` and a 5-set `S` with every edge outside `R` blue.

For every pair `L subseteq R`, all 5 points of `S` lie in `H`, saturating `|H| = 5`; hence every 4-subset of `S` and every `R \ L` (all 4-subsets of `R`) are `C`-colored. Consider any vertex `V = {r} U (S \ {s, t})` with `r in R` and distinct `s, t in S`. Its blue label is blocked by its blue edges, and its `C` label is blocked by the 5 disjoint `C`-colored 4-subsets of `R \ {r}`; therefore `ell(V) = red`. Let `a_s(r)` count red-colored 4-sets of the form `{s} U A` (`A subseteq R \ {r}`, `|A| = 3`), and let `e_{st}(r)` count red-colored 4-sets of the form `{s, t} U B` (`B subseteq R \ {r}`, `|B| = 2`). Unique red witnessing at `V` gives:

```text
a_s(r) + a_t(r) + e_{st}(r) = 1   for all r in R and distinct s, t in S.
```

The supports of `a_s` in `R` are pairwise disjoint across `s in S` (else `a_s(r) + a_t(r) >= 2`), and any nonempty support contains at least 3 points (the 3 points of `R` outside the 3-subset `A`). Since `|R| = 6`, at most two `a_s` are nonzero, so at least three vanish identically. Picking two vanishing indices `s, t` gives `e_{st}(r) = 1` for all 6 values `r in R`, so `sum_{r in R} e_{st}(r) = 6`. Yet each red-colored `{s, t} U B` contributes `|R \ B| = 4` to this sum, contradicting `4 \nmid 6`. Thus `F(11, 4) >= 4`. QED.

---

## 4. Excluding Three Partial Colors on Triples for Every `n >= 13` (Tier 2 + Tier 3)

### 4.1 Single-Class Trace Obstructions and Class-Size Lower Bound (Tier 3)

Protecting a pair of members of one color restricts tests to `[n] \ U`. Projecting each member of the remaining classes onto a subset `M subseteq [n] \ U` (`|M| = m`) by intersection retains multiplicity. For `h`-point tests inside `M`, a single surviving class `C` must cover every `(m - h)`-subset of `M` uniquely, so distinct members have trace union `>= m - h + 1`.

1. **Single class impossible for `m >= 7, h = 3` and `m >= 6, h = 2`:** Restrict to `7` or `6` points respectively. Every 4-set contains a unique trace, so pair unions are `>= 5`. Empty and singleton traces are impossible. Without a pair trace, triples share no pair: at most `7` on `7` points (covering `<= 28 < 35` four-sets) or `4` on `6` points (covering `<= 12 < 15` four-sets). With a pair trace (unique), remaining triples must avoid it: at most `3` on `5` points (`10 + 12 = 22 < 35`) or `1` on `4` points (`6 + 3 = 9 < 15`).
2. **Linear single class impossible for `m = 6, h = 3`:** If original triples are linear (pairwise intersection `<= 1`), an empty trace conflicts with any other, a singleton forces all 10 complementary triples (violating linearity), and otherwise pair traces are disjoint (`<= 3`, covering `<= 12` triples) while triple traces are linear (`<= 5`), totaling `<= 17 < 20`.
3. **Every class has size `>= 2` at `n >= 13`:** Hitting an absent or singleton class with 1 point leaves two classes covering `h = 2` tests on `n - 1 >= 12` points. If both have `>= 2` survivors, protecting one pair leaves `>= 6` points, contradicting `m >= 6, h = 2`. Otherwise hitting/padding one more point leaves a single class covering `h = 1` tests on `>= 11` points (impossible by avoiding two members or hitting one).

### 4.2 Two-Color Trace Exhaustion on 9 and 10 Points (Tier 2 + Tier 3)

After protecting an initial pair, restrict to `m = 9` or `m = 10` remaining points whenever available. Let `d` be the minimum union of two traces from distinct members of either surviving class. Protecting a minimizing pair and invoking the 7-point obstruction gives `d >= m - 6`. No repeated trace can occur (size `<= 2` violates `d >= m - 6`; size `3` specifies the unique original triple).

Enumerating `0 <= a <= b <= 3` and `max(b, m - 6) <= d <= a + b` (excluding `a = b = d`) yields exactly 19 feasible configurations: 7 at `m = 10` and 12 at `m = 9`. The 18 Tier 2 certificates `proofs/t*.lrat.gz` refute all 7 cases at `m = 10` and 11 of the 12 cases at `m = 9`, leaving only `(m = 9, d = 3, a = 0, b = 3)`. In that sole surviving configuration, one surviving class has an empty trace (an original triple inside the protected union `U`) and all its other traces are full triples (disjoint from `U`). Protecting one such outside triple leaves 6 points on which the third class must cover all triples uniquely, impossible if all classes are linear.

- **For `n >= 15`:** Every pair leaves `>= 9` points. A nonlinear pair (intersection 2, union 4) leaves `>= 11 >= 10` points (refuted by `t10*`). Hence all classes are linear, impossible on 9 points.
- **For `n = 14`:** A nonlinear pair leaves 10 points (refuted by `t10*`). A linear intersecting pair leaves 9 points (impossible for linear classes). All-matching colorings are refuted by Tier 2 certificate `s14r0d0`.
- **For `n = 13` (matching and linear):** All-matching colorings are refuted by `s13r0d0`. If all classes are linear with an intersecting anchor pair (union 5), the remaining 8 points have minimum trace union `3 <= d <= 6` (by the 6-point linear obstruction), and the 4 Tier 2 certificates `s13r1d3..s13r1d6` refute every case.

### 4.3 Nonlinear Case at `n = 13` (Tier 3)

By the 9-point conclusion above, every same-color union-4 pair `D` forces a different-color *companion* triple inside `D`, and every other member of that companion's color must avoid `D`.

Fix such a `D`, a companion triple inside `D`, and one additional triple of the companion's color outside `D` (which exists since every class has size `>= 2`). On the remaining 6 points `Q`, the third color `B` forms an exact triple trace system. An empty trace conflicts with any other trace. A singleton trace forces all triples on the other 5 points into `B`, producing a monochromatic 4-set with no possible companion. Pair traces must be pairwise disjoint (a matching), and every triple avoiding all pair traces must belong to `B`. If there are at most 2 matched pairs, some 4-subset of `Q` avoids all pairs and has all four of its triples in `B`, again leaving no companion.

Hence `B` has a perfect matching of 3 pair traces on `Q`. Fix any matched pair `ij`. Choosing one point from each of the other two matched pairs gives 4 distinct 4-sets `E` containing `ij`; in each `E`, the two triples omitting `i` or `j` belong to `B`, so `E` must contain a companion triple containing `ij` and one of the other two chosen points. Because one triple covers at most two of the four choices of `E`, each matched pair requires `>= 2` distinct companions inside `Q`, and no triple contains two matched pairs, forcing `>= 6` distinct companions inside `Q`. Yet companions of the same color must be pairwise disjoint by the avoidance property, so each of the two other colors contributes at most `2` companions in `Q`, giving `<= 4 < 6`. Contradiction. QED.

---

## 5. Four-Set Lower Bounds (`K(n, 4)`, Tier 2 + Tier 3)

### 5.1 Single-Class Exact-Trace Obstructions (`h = 4`, `|C| >= 2`, Tier 3)

1. **`m = 9` (5-sets covered uniquely, pair unions `>= 6`):** Empty and singleton traces are impossible. A pair trace forces all other traces to be 4-sets avoiding it; testing one point of the pair with any four of the remaining seven forces every 4-set on those seven, contradicting pair union `>= 6`. A triple trace `T` forces every outside triple `Y` (otherwise in `Y U {u, v}` for each pair `uv subseteq T`, exactly one of `u, v` extends `Y` to a trace, impossible on a triangle), violating pair union `>= 6`. Full 4-traces cover 5 five-sets each, and `5 \nmid 126 = binom(9, 5)`.
2. **`m = 8` (4-sets covered uniquely, pair unions `>= 5`):** Suppose no two full 4-traces share 3 points (in particular if original 4-sets satisfy `|T_1 cap T_2| <= 2`, as formalized in Lean `m8_k4_trace_impossible_of_inter_le_2`). Then `|C_0| = |C_1| = 0`, `|C_4| <= 56/4 = 14`, and `|C_2| <= 1`. Without a pair trace, `|C_3| <= floor(28/3) = 9`, covering `<= 9*5 + 14 = 59 < 70`. With a pair trace, `|C_3| <= floor(15/3) = 5` on the remaining 6 points, covering `<= 15 + 5*5 + 14 = 54 < 70`.
3. **`m = 7` (linear family with `>= 3` members, disjoint if `= 3`):** An empty trace forces all others to be full 4-traces (impossible: 3 linear 4-sets need `>= 9` points, 2 disjoint need `8`). A singleton forces all 20 complementary triples. Otherwise pair traces are disjoint, leaving 4 points containing no pair trace, whose four triples must all occur, violating linearity.

### 5.2 Two Partial Colors (`P(n, 4) >= 3` for `n >= 11`, Tier 2 + Tier 3; Lean for `n >= 16`)

For `n >= 11`, neither class can be hit by 2 points: otherwise the other class covers `h = 2` tests on `>= 9` points (restricting to 9 points forces pair unions `>= 8`, allowing `<= 2` disjoint 4-sets covering `<= 20 < 36` pairs). For `n >= 12`, neither class can be hit by 3 points (leaving `h = 1` on `>= 9` points), so every class has `>= 4` members.

Let `r` be the maximum within-class intersection of two distinct members:
- `n = 11`: Tier 2 LRATs `p11k4r0h4`, `p11k4r1h4`, `q11r2`, `q11r3` refute `r = 0, 1, 2, 3`.
- `n = 12, 13`: Tier 2 LRATs `q12r1..3`, `q13r1..3` refute `r = 1, 2, 3`; `r = 0` needs 4 disjoint 4-sets (`16 > n`).
- `n = 14, 15`: Protecting a maximizing pair leaves `n - 8 + r` points; `>= 9`, `8` (with `r <= 2`), and `7` (with `r <= 1`) fail by Section 5.1, and `r = 0` at `n = 14` needs `16 > 14`.
- `n >= 16`: Covered unconditionally by Tier 1 Lean `partial_k4_q2_n16` (`n >= 4k`).

### 5.3 Three Partial Colors at `n = 20, 21` (`P(n, 4) >= 4`, Tier 3; Lean for `n >= 22`)

Suppose three partial colors suffice for `n >= 20`. No class can be hit by 2 points (else the other two cover `h = 2` on `>= 18` points: protecting a pair of one leaves `>= 10` points to avoid two of the other, or hitting a singleton leaves `h = 1` on `>= 17` points). Thus each class has `>= 3` members, disjoint if size 3.

1. **No pair leaves `>= 14` points:** Project the other two classes onto 14 remaining points and let `e` be their minimum same-class trace union there. By Section 5.1 (`m = 9`), `e >= 6`. At `e = 6`, protecting a minimizing pair leaves 8 points, forcing two full 4-traces sharing 3 points (union 5, contradicting `e = 6`). At `e = 7`, both projected classes are linear and satisfy the 7-point obstruction (including disjointness for size 3). At `e = 8`, both classes are 3-matchings of full 4-sets. Outside `B_1 U B_2`, `C` must cover pairs on 6 points uniquely with disjoint traces, forcing an empty trace `C_1 subseteq B_1 U B_2` meeting both `B_1` and `B_2`. Every other member of `C` uses `>= 3` points outside `B_1 U B_2`. Repeating with `B_1, B_3` and `B_2, B_3` forces `C_1` to have trace size `>= 3` outside each of those pairs, so `|C_1 cap B_1| <= 1` and `|C_1 cap B_2| <= 1`, contradicting `|C_1| = 4`.
2. **Reduction to `n = 20, 21`:** Consequently `n <= 21`, all classes are linear (and matchings at `n = 21`), and any two protected pairs from different colors have combined union `>= n - 6` (by the 9-, 8-, and 7-point obstructions on the third class).
3. **Eliminating union-7 pairs at `n = 20`:** Suppose color `A` has a union-7 pair `D` and color `B` has a pair `E` with `|D U E| = 14`. Then `C` covers pairs on the 6 outside points. An empty trace puts a member `C_1 subseteq D U E`, but pairing `C_1` with any other member of `C` permits `<= 1` point in `D` and `<= 2` in `E` (by combined union `>= 14`), too small for `|C_1| = 4`. Without an empty trace, at most one singleton occurs, so two incident pair traces occur; their linear original `C`-members have union 7 and 4 distinct points in `D U E`, yet must miss `D` and meet `E` in `<= 1` point, impossible. Thus every `B`-pair and `C`-pair has union 8 entirely outside `D`, forcing two 3-matchings on 13 points whose supports share `>= 11` points. Among the 9 cross-pair choices, each common point is counted 4 times, so some cross-pair overlaps in `>= ceil(44/9) = 5 >= 3` points, violating combined union `>= 14`.
4. **Eliminating all-matching configurations (`n = 20, 21`):** If a combined union of 14 occurs at `n = 20`, the 6-point pair test forces an empty trace meeting each protected union in exactly 2 points, forcing every remaining member of its color to avoid both unions (two disjoint 4-sets cannot fit on 6 points). Otherwise cross-pair overlaps are `<= 1`. Any overlap of 1 gives a protected union of 15, leaving 5 or 6 points where every third-color member uses `<= 2` protected points (impossible for `h = 1` on 5 points or for the required empty trace on 6 points). Zero overlap everywhere requires 9 disjoint 4-sets (`36 > n`). QED.

---

## 6. DIMACS CNF Encodings and Symmetry-Breaking Soundness

All normalizations below preserve at least one representative of every qualifying coloring orbit under ground permutations (`S_n`) and positive color permutations (`S_q`). All indices start at `0`, and DIMACS variables start at `1`. Each formula is regenerated portably by [scripts/reproduce.py](scripts/reproduce.py).

### 6.1 Full Two-Color Cases (`f7k3`, `f8k3`, `f9k4`, `f10k4` via [scripts/search.cpp](scripts/search.cpp))

Enumerate `k`-sets in increasing integer-bitmask order `V_0 < ... < V_{N-1}`. Variable `2i + c + 1` (`c in {0, 1}`) encodes vertex `i` receiving color `c + 1`. Pairwise exclusion and a 2-literal row disjunction enforce exactly one color per vertex. For each test `a`, a disjunction selects at least one color `c` via selector `u`; `u` implies at least one disjoint neighbor of color `c`, and a sequential prefix-flag chain (`prev -> next`, `z -> next`, `u & prev -> -z`) forbids two neighbors of color `c`. Setting each prefix flag to the exact disjunction of preceding neighbor memberships extends any valid coloring. For symmetry breaking, pick a witnessing color for the last vertex `V_{N-1}`, rename it to color `1` (`c = 0`), and permute `[n] \ V_{N-1}` so its unique witness is `V_0 = {0, ..., k - 1}`, justifying unit `x(0, 0)` and negative units `-x(j, 0)` for all other neighbors `V_j` of `V_{N-1}`.

### 6.2 Partial Two-Color Cases (`p*` and `q*` via [scripts/two.cpp](scripts/two.cpp))

Membership variables `2i + c + 1` (`c in {0, 1}`) have pairwise exclusion (uncolored `0` allowed). Variable `2N + 1 + l` selects color `1` (true) or color `2` (false) as witness for test `l`. Each chosen color requires a disjoint member. For each same-color pair `(i, j)` with `|V_i cap V_j| <= r` and union `u = V_i | V_j` having at least `h` outside points, `x_i & x_j -> flag(u, c)` and `flag(u, c)` forbids selecting color `c` on every test disjoint from `u`. Setting `flag(u, c)` to the exact disjunction of realized pairs extends any valid coloring.

Parameter `r` is the maximum intersection of two distinct same-color vertices (if every class has `<= 1` member, a padded hitting test defeats both). Fixing an attaining pair in color `1` on `{0..k-1}` and `{0..r-1} U {k..2k-r-1}` justifies the two unit clauses and forbids intersections `> r`. The `q*` cases (`two.cpp ... strong`, valid for `k = h = 4, n >= 11`) additionally add the independently proved hitting-set clauses (`t = 2` at `n = 11`, `t = 3` at `n = 12, 13`) and within-block lexicographic maximality constraints over all transpositions preserving the four anchor cells `{0..r-1}`, `{r..k-1}`, `{k..2k-r-1}`, `{2k-r..n-1}`.

### 6.3 Partial Three-Color Cases (`s13r0d0`, `s13r1d3..6`, `s14r0d0` via [scripts/tri.cpp](scripts/tri.cpp))

Variables `3i + c + 1` (`c in {0, 1, 2}` for `A, B, C`) encode optional vertex memberships (at most one per vertex); variables `3N + 3l + c + 1` select at least one witness color per test `l`. Union flags forbid selecting color `c` when two disjoint-from-test members of color `c` exist. An attaining pair of intersection `r` is normalized in color `A` with union `D = {0..5-r}`. When `d > 0` (`s13r1d3..6`), `d` is the minimum external union `|u \ D|` over all same-color pairs in `B` or `C` (`3 <= d <= 6`); swapping `B, C` and permuting `[n] \ D` puts an attaining pair in `B` on the first `d` points outside `D`, forbidding smaller external unions in `B, C` and requiring an oriented realizing pair `(i, j)` for any true eligible `B`-flag. Adjacent-transposition lexicographic maximality is enforced within each anchor block (splitting `[n] \ D` at `d` when active) in column order `B, C, A`.

**Soundness of lexicographic clauses (`q*` and `s*`):** Over the finite orbit of a valid coloring under the stabilizer subgroup preserving all anchor blocks, choose the lexicographically largest membership bitstring (with `1 > 0`). Every transposition `z < w` in the stabilizer must yield a bitstring no larger; visiting only masks containing `z` and not `w` (the smaller mask of each swapped pair) in column order and chaining prefix-equality flags (`last & x = y -> next`) enforces `x >= y` at the first differing position. Because the true orbit maximum simultaneously satisfies every transposition comparison, all transposition constraints are jointly satisfiable without assuming the transpositions commute.

### 6.4 Trace Cases (`t9*` and `t10*` via [scripts/trace.py](scripts/trace.py))

Subsets of `[m]` of size `0..3` are ordered by size then lexicographically, with two membership variables per subset (`c in {1, 2}`). Full triples cannot carry both colors; smaller traces may appear in both. Same-color trace pairs with union `< d` are forbidden. One signed selector per 3-point test enforces existence and pairwise exclusion among disjoint traces of its chosen color. Class 2 has disjunctions enforcing `>= 2` members. Class 1 fixes a minimizing pair of sizes `a <= b` with union `{0..d-1}`, first trace `{0..a-1}`, and second trace `{d-b..d-1}`. Relaxing lifts from original triples to arbitrary trace subsets can only enlarge the solution space, preserving UNSAT soundness.

---

## 7. Portable Regeneration and Verification

All regeneration and verification scripts live in [scripts/](scripts/) with zero hardcoded paths:

```sh
# Regenerate all 50 CNFs and verify exact clause-multiset and byte-for-byte identity:
python3 -O scripts/reproduce.py

# Verify all 56 witnesses and all 50 CNF/LRAT pure-RUP refutations (reassembling q11r2.lrat.gz):
python3 -O scripts/audit.py

# Optional: regenerate an individual LRAT proof from any CNF using local CaDiCaL:
# scripts/certify.sh /tmp/my_copy_of_f7k3
# scripts/trimmed.sh /tmp/my_copy_of_p10k3r0h3
```

Note the distinction between CNF verification and LRAT regeneration: `scripts/reproduce.py` checks both exact clause-multiset equality and byte-for-byte CNF identity against `proofs/*.cnf.gz`, whereas regenerating fresh LRAT proofs with `scripts/certify.sh` or `scripts/trimmed.sh` depends on the installed CaDiCaL version and flags (so regenerated LRAT streams need not match archived `.lrat.gz` files byte-for-byte, while `verifier/verifier_frozen.py` certifies any valid pure-RUP stream independently).
