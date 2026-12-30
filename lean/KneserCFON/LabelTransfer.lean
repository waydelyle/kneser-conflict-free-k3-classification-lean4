/-
KneserCFON/LabelTransfer.lean
Pure Init-only Lean 4 formalization of:
1. Explicit finite witness-label extraction and partial erasure.
2. Outside-k-Set Lemma for arbitrary n, k, q.
3. Johnson graph J(n, k) adjacent differently-labeled pair lemma.
4. Sharp Union Bound |W| <= (q - 1) * k for all k >= 2, q >= 3.
5. General-k, general-q Partial-to-Full Transfer Theorems:
   - n >= k^2 + k + 2: P(n, k) >= k + 1 -> F(n, k) >= k + 2 (conditional quadratic transfer).
   - Corollaries for k = 3 (n >= 14) and k = 4 (n >= 22, q = 2 at n >= 10, q = 4 at n >= 17).
6. General-k, q = 3 Exact Missing-Label / Divisibility Transfer:
   - All k >= 3, n >= 2k + 3 with (n - 2k + 1) not dividing k (in particular all n >= 3k):
     P(n, k) >= 3 -> F(n, k) >= 4 (corollaries: k = 3 at n >= 9, k = 4 at n >= 12).
Zero Mathlib, zero external dependencies, zero sorry, zero native_decide.
-/

import KneserCFON.Basic

namespace KneserCFON

instance instDecidableKAdj {n k : Nat} (X Y : KVertex n k) : Decidable (KAdj X Y) :=
  Subset.instDecidableDisj X.1 Y.1

/-! ## Small pure-Init helpers for `Fin 3` and list filtering -/

theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  obtain ⟨v, hv⟩ := j
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

theorem fin3_third_of_ne (a b : Fin 3) (hne : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x ≠ a -> x ≠ b -> x = c := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨2, by decide, by decide, fun x h1 h2 => by rcases fin3_cases x with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨1, by decide, by decide, fun x h1 h2 => by rcases fin3_cases x with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨2, by decide, by decide, fun x h1 h2 => by rcases fin3_cases x with rfl | rfl | rfl <;> simp_all⟩
  · exact absurd rfl hne
  · exact ⟨0, by decide, by decide, fun x h1 h2 => by rcases fin3_cases x with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨1, by decide, by decide, fun x h1 h2 => by rcases fin3_cases x with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨0, by decide, by decide, fun x h1 h2 => by rcases fin3_cases x with rfl | rfl | rfl <;> simp_all⟩
  · exact absurd rfl hne

theorem length_filter_ne_of_mem {α : Type} [DecidableEq α]
    (l : List α) (c : α) (hnd : l.Nodup) (hmem : c ∈ l) :
    (l.filter (fun j => decide (j ≠ c))).length + 1 = l.length := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    by_cases ha : a = c
    · subst ha
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hf : tl.filter (fun j => decide (j ≠ a)) = tl := by
        rw [List.filter_eq_self]
        intro x hx; simp only [decide_eq_true_eq]; exact fun h => hnot (h ▸ hx)
      rw [hf]
    · have htl : c ∈ tl := by
        cases hmem with
        | head => exact absurd rfl ha
        | tail _ h => exact h
      simp only [List.filter_cons, ha, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte, List.length_cons]
      have hih := ih hnd_tl htl
      rw [← hih]

/-! ## Constructive witness-label extraction and partial erasure -/

/-- All vertices of `K(n, k)` as a deduplicated list. -/
def allKVertices (n k : Nat) : List (KVertex n k) :=
  (Subset.kSubsetsOf (Subset.univ (n := n)) k).pmap
    (fun s hs => ⟨s, hs⟩)
    (fun s hs => ((Subset.mem_kSubsetsOf Subset.univ k s).mp hs).2)

theorem mem_allKVertices {n k : Nat} (X : KVertex n k) :
    X ∈ allKVertices n k := by
  unfold allKVertices
  rw [List.mem_pmap]
  refine ⟨X.1, ?_, rfl⟩
  rw [Subset.mem_kSubsetsOf]
  exact ⟨fun _ _ => rfl, X.2⟩

theorem nodup_pmap_kvertex {n k : Nat} (l : List (Subset n))
    (h : ∀ s ∈ l, Subset.card s = k) (hnd : l.Nodup) :
    (l.pmap (fun s hs => (⟨s, hs⟩ : KVertex n k)) h).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    rw [List.pmap, List.nodup_cons]
    refine ⟨?_, ih _ hnd_tl⟩
    intro hmem
    rw [List.mem_pmap] at hmem
    obtain ⟨b, hbtl, heq⟩ := hmem
    have hab : b = a := congrArg Subtype.val heq
    subst hab
    exact hnot hbtl

theorem nodup_allKVertices (n k : Nat) : (allKVertices n k).Nodup :=
  nodup_pmap_kvertex _ _ (Subset.nodup_kSubsetsOf (Subset.univ (n := n)) k)

/-- Decidable check for whether `col` occurs with multiplicity exactly 1 in `N(X)`. -/
def hasUniqueWitnessBool {n k : Nat} (c : KVertex n k -> Nat) (q : Nat)
    (X : KVertex n k) (col : Nat) : Bool :=
  decide (1 ≤ col ∧ col ≤ q) &&
    decide ((allKVertices n k).countP (fun Y => decide (KAdj X Y ∧ c Y = col)) = 1)

theorem countP_eq_one_iff {α : Type} (l : List α) (p : α -> Bool) (hnd : l.Nodup) :
    l.countP p = 1 ↔ ∃ y ∈ l, p y = true ∧ ∀ z ∈ l, p z = true -> z = y := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih hnd_tl]
      constructor
      · intro ⟨y, hy, hpy, huniq⟩
        refine ⟨y, List.mem_cons_of_mem a hy, hpy, ?_⟩
        intro z hz hpz
        cases hz with
        | head => rw [hpa] at hpz; cases hpz
        | tail _ hzt => exact huniq z hzt hpz
      · intro ⟨y, hy, hpy, huniq⟩
        cases hy with
        | head => rw [hpa] at hpy; cases hpy
        | tail _ hyt =>
          exact ⟨y, hyt, hpy, fun z hzt hpz => huniq z (List.mem_cons_of_mem a hzt) hpz⟩
    · simp only [↓reduceIte]
      constructor
      · intro hcnt
        have hzero : tl.countP p = 0 := by omega
        rw [List.countP_eq_zero] at hzero
        refine ⟨a, List.mem_cons_self, hpa, ?_⟩
        intro z hz hpz
        cases hz with
        | head => rfl
        | tail _ hzt => exact absurd hpz (hzero z hzt)
      · intro ⟨y, hy, hpy, huniq⟩
        have hay : a = y := huniq a List.mem_cons_self hpa
        subst hay
        have hzero : tl.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro z hzt hpz
          have hza := huniq z (List.mem_cons_of_mem a hzt) hpz
          subst hza
          exact hnot hzt
        omega

theorem hasUniqueWitnessBool_iff {n k : Nat} (c : KVertex n k -> Nat) (q : Nat)
    (X : KVertex n k) (col : Nat) :
    hasUniqueWitnessBool c q X col = true ↔ HasUniqueWitness c q X col := by
  unfold hasUniqueWitnessBool HasUniqueWitness
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      countP_eq_one_iff _ _ (nodup_allKVertices n k)]
  constructor
  · intro ⟨⟨h1, h2⟩, Y, _, hY, huniq⟩
    simp only [decide_eq_true_eq] at hY
    refine ⟨h1, h2, Y, hY.1, hY.2, ?_⟩
    intro Z hXZ hcZ
    exact huniq Z (mem_allKVertices Z) (by simp [hXZ, hcZ])
  · intro ⟨h1, h2, Y, hXY, hcY, huniq⟩
    refine ⟨⟨h1, h2⟩, Y, mem_allKVertices Y, by simp [hXY, hcY], ?_⟩
    intro Z _ hZ
    simp only [decide_eq_true_eq] at hZ
    exact huniq Z hZ.1 hZ.2

def findWitnessLabelAux {n k : Nat} (c : KVertex n k -> Nat) (q : Nat)
    (X : KVertex n k) : List (Fin q) -> Option (Fin q)
  | [] => none
  | j :: js =>
    if hasUniqueWitnessBool c q X (j.val + 1) then some j
    else findWitnessLabelAux c q X js

theorem findWitnessLabelAux_spec {n k : Nat} (c : KVertex n k -> Nat) (q : Nat)
    (X : KVertex n k) (l : List (Fin q))
    (hex : ∃ j ∈ l, HasUniqueWitness c q X (j.val + 1)) :
    ∃ j : Fin q, findWitnessLabelAux c q X l = some j ∧
      HasUniqueWitness c q X (j.val + 1) := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := hex; cases hm
  | cons a tl ih =>
    unfold findWitnessLabelAux
    cases h : hasUniqueWitnessBool c q X (a.val + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj, hju⟩ := hex
      cases hj with
      | head =>
        have := (hasUniqueWitnessBool_iff c q X (a.val + 1)).mpr hju
        rw [h] at this; cases this
      | tail _ hjt => exact ih ⟨j, hjt, hju⟩
    · simp only [↓reduceIte]
      exact ⟨a, rfl, (hasUniqueWitnessBool_iff c q X (a.val + 1)).mp h⟩

/-- Explicit finite-search witness-label map `ell : KVertex n k -> Fin q`
    (transitive `Init` proofs depend on `[propext, Classical.choice, Quot.sound]`). -/
theorem exists_witness_label_map {n k q : Nat} {c : KVertex n k -> Nat}
    (hc : IsFullCFON n k q c) (hq : 1 ≤ q) :
    ∃ ell : KVertex n k -> Fin q,
      ∀ X : KVertex n k, HasUniqueWitness c q X ((ell X).val + 1) := by
  let fallback : Fin q := ⟨0, by omega⟩
  let ell : KVertex n k -> Fin q := fun X =>
    match findWitnessLabelAux c q X (List.finRange q) with
    | some j => j
    | none => fallback
  refine ⟨ell, ?_⟩
  intro X
  obtain ⟨col, hcol⟩ := hc.2 X
  have h1 : 1 ≤ col := hcol.1
  have h2 : col ≤ q := hcol.2.1
  let j0 : Fin q := ⟨col - 1, by omega⟩
  have hj0 : j0.val + 1 = col := by simp [j0]; omega
  obtain ⟨j, hj_eq, hj_wit⟩ := findWitnessLabelAux_spec c q X (List.finRange q)
    ⟨j0, List.mem_finRange j0, by rw [hj0]; exact hcol⟩
  dsimp only [ell]
  rw [hj_eq]
  exact hj_wit

/-- Lemma 1 (Partial Erasure): If some label `j : Fin q` is unused, erasing color `j + 1`
yields a valid partial `(q - 1)`-coloring. -/
theorem partial_of_unused_label {n k q : Nat} {c : KVertex n k -> Nat}
    {ell : KVertex n k -> Fin q}
    (hc : IsFullCFON n k q c)
    (hell : ∀ X, HasUniqueWitness c q X ((ell X).val + 1))
    (j : Fin q) (hunused : ∀ X : KVertex n k, ell X ≠ j) :
    ∃ c' : KVertex n k -> Nat, IsPartialCFON n k (q - 1) c' := by
  let remap : Nat -> Nat := fun col =>
    if col = j.val + 1 then 0
    else if col < j.val + 1 then col
    else col - 1
  let c' : KVertex n k -> Nat := fun X => remap (c X)
  have hremap_inj : ∀ a b : Nat, 1 ≤ a -> a ≤ q -> a ≠ j.val + 1 ->
      1 ≤ b -> b ≤ q -> remap b = remap a -> b = a := by
    intro a b ha1 haq hane hb1 hbq heq
    dsimp only [remap] at heq
    by_cases hb : b = j.val + 1
    · by_cases ha_lt : a < j.val + 1
      · simp [hb, hane, ha_lt] at heq; omega
      · simp [hb, hane, ha_lt] at heq; omega
    · by_cases hb_lt : b < j.val + 1 <;> by_cases ha_lt : a < j.val + 1 <;>
        simp [hb, hane, hb_lt, ha_lt] at heq <;> omega
  refine ⟨c', ?_, ?_⟩
  · intro X
    have ⟨h1, hq⟩ := hc.1 X
    dsimp only [c', remap]
    split
    · omega
    · split <;> omega
  · intro X
    have hne : ell X ≠ j := hunused X
    have hne_val : (ell X).val + 1 ≠ j.val + 1 := fun h => hne (Fin.ext (by omega))
    obtain ⟨h1, hq, Y, hXY, hcY, huniq⟩ := hell X
    let col' := remap ((ell X).val + 1)
    have hcol'_pos : 1 ≤ col' := by
      dsimp only [col', remap]
      split
      · exact absurd (by assumption) hne_val
      · split <;> omega
    have hcol'_le : col' ≤ q - 1 := by
      dsimp only [col', remap]
      split
      · exact absurd (by assumption) hne_val
      · split <;> omega
    refine ⟨col', hcol'_pos, hcol'_le, Y, hXY, ?_, ?_⟩
    · dsimp only [c', col']; rw [hcY]
    · intro Z hXZ hc'Z
      have ⟨hZ1, hZq⟩ := hc.1 Z
      have hcZ : c Z = (ell X).val + 1 :=
        hremap_inj ((ell X).val + 1) (c Z) h1 hq hne_val hZ1 hZq hc'Z
      exact huniq Z hXZ hcZ

/-- Constructive surjectivity: if no partial `(q - 1)`-coloring exists, `ell` is surjective. -/
theorem label_surjective_of_no_partial {n k q : Nat} {c : KVertex n k -> Nat}
    {ell : KVertex n k -> Fin q}
    (hc : IsFullCFON n k q c)
    (hell : ∀ X, HasUniqueWitness c q X ((ell X).val + 1))
    (hno : ¬ ∃ c' : KVertex n k -> Nat, IsPartialCFON n k (q - 1) c') :
    ∀ j : Fin q, ∃ X : KVertex n k, ell X = j := by
  intro j
  cases hfind : (allKVertices n k).find? (fun X => decide (ell X = j)) with
  | some X =>
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    exact ⟨X, hpred⟩
  | none =>
    have hunused : ∀ X : KVertex n k, ell X ≠ j := by
      intro X heq
      have hnone := List.find?_eq_none.mp hfind X (mem_allKVertices X)
      simp [heq] at hnone
    exact absurd (partial_of_unused_label hc hell j hunused) hno

/-! ## Union of a `Fin q`-indexed family of subsets -/

def unionFin {n q : Nat} (fs : Fin q -> Subset n) : Subset n :=
  fun i => (List.finRange q).any (fun j => fs j i)

theorem mem_unionFin {n q : Nat} (fs : Fin q -> Subset n) (i : Fin n) :
    unionFin fs i = true ↔ ∃ j : Fin q, fs j i = true := by
  unfold unionFin
  rw [List.any_eq_true]
  constructor
  · intro ⟨j, _, hj⟩; exact ⟨j, hj⟩
  · intro ⟨j, hj⟩; exact ⟨j, List.mem_finRange j, hj⟩

theorem sub_unionFin {n q : Nat} (fs : Fin q -> Subset n) (j : Fin q) :
    Subset.Sub (fs j) (unionFin fs) := by
  intro i hi
  exact (mem_unionFin fs i).mpr ⟨j, hi⟩

theorem card_unionList_le {n : Nat} :
    ∀ (l : List (Subset n)),
      Subset.card (fun i => l.any (fun s => s i)) ≤ (l.map Subset.card).sum := by
  intro l
  induction l with
  | nil =>
    simp only [List.any_nil, List.map_nil, List.sum_nil]
    exact Nat.le_of_eq Subset.card_empty
  | cons s tl ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    have hle := Subset.card_union_le s (fun i => tl.any (fun t => t i))
    exact Nat.le_trans hle (Nat.add_le_add_left ih _)

theorem sum_const_eq_mul {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm]

/-! ## Lemma 2: Outside-`k`-Set Lemma for arbitrary `n, k, q` -/

theorem outside_k_set_bound {n k q : Nat} {c : KVertex n k -> Nat}
    {ell : KVertex n k -> Fin q}
    (hc : IsFullCFON n k q c)
    (hell : ∀ X, HasUniqueWitness c q X ((ell X).val + 1))
    (xs : Fin q -> KVertex n k)
    (hxs : ∀ j : Fin q, ell (xs j) = j) :
    choose (n - Subset.card (unionFin (fun j => (xs j).1))) k ≤ q := by
  let W : Subset n := unionFin (fun j => (xs j).1)
  let outside : List (Subset n) := Subset.kSubsetsOf (Subset.compl W) k
  have hlen : outside.length = choose (n - Subset.card W) k := by
    unfold outside
    rw [Subset.length_kSubsetsOf]
    have hcomp := Subset.card_compl_add W
    have : Subset.card (Subset.compl W) = n - Subset.card W := by omega
    rw [this]
  have hnd : outside.Nodup := Subset.nodup_kSubsetsOf (Subset.compl W) k
  let colorOf : Subset n -> Nat := fun s =>
    if h : Subset.card s = k then c ⟨s, h⟩ else 0
  let palette : List Nat := (List.finRange q).map (fun j => j.val + 1)
  have hpal_len : palette.length = q := by
    simp [palette, List.length_finRange]
  have hmaps : ∀ s ∈ outside, colorOf s ∈ palette := by
    intro s hs
    have ⟨_, hcard⟩ := (Subset.mem_kSubsetsOf (Subset.compl W) k s).mp hs
    have ⟨h1, hq⟩ := hc.1 ⟨s, hcard⟩
    dsimp only [colorOf]
    simp only [hcard, ↓reduceDIte, palette, List.mem_map]
    refine ⟨⟨c ⟨s, hcard⟩ - 1, by omega⟩, List.mem_finRange _, by dsimp; omega⟩
  have hinj : ∀ s1 ∈ outside, ∀ s2 ∈ outside, colorOf s1 = colorOf s2 -> s1 = s2 := by
    intro s1 hs1 s2 hs2 heq
    have ⟨hsub1, hcard1⟩ := (Subset.mem_kSubsetsOf (Subset.compl W) k s1).mp hs1
    have ⟨hsub2, hcard2⟩ := (Subset.mem_kSubsetsOf (Subset.compl W) k s2).mp hs2
    dsimp only [colorOf] at heq
    simp only [hcard1, hcard2, ↓reduceDIte] at heq
    let Y1 : KVertex n k := ⟨s1, hcard1⟩
    let Y2 : KVertex n k := ⟨s2, hcard2⟩
    have ⟨h1, hq⟩ := hc.1 Y1
    let j : Fin q := ⟨c Y1 - 1, by omega⟩
    have hj_val : j.val + 1 = c Y1 := by simp [j]; omega
    have hwit := hell (xs j)
    rw [hxs j, hj_val] at hwit
    obtain ⟨_, _, Y0, _, _, huniq⟩ := hwit
    have hdisj1 : KAdj (xs j) Y1 := by
      have hW : Subset.Disj Y1.1 W := Subset.disj_iff_sub_compl.mpr hsub1
      exact Subset.disj_symm (fun i hi => by
        have hWi := hW i hi
        cases hxi : (xs j).1 i
        · rfl
        · have hsubW : W i = true := sub_unionFin (fun j' => (xs j').1) j i hxi
          rw [hsubW] at hWi; cases hWi)
    have hdisj2 : KAdj (xs j) Y2 := by
      have hW : Subset.Disj Y2.1 W := Subset.disj_iff_sub_compl.mpr hsub2
      exact Subset.disj_symm (fun i hi => by
        have hWi := hW i hi
        cases hxi : (xs j).1 i
        · rfl
        · have hsubW : W i = true := sub_unionFin (fun j' => (xs j').1) j i hxi
          rw [hsubW] at hWi; cases hWi)
    have h1eq : Y1 = Y0 := huniq Y1 hdisj1 rfl
    have h2eq : Y2 = Y0 := huniq Y2 hdisj2 heq.symm
    exact congrArg Subtype.val (h1eq.trans h2eq.symm)
  have hle := Subset.length_le_of_inj_on_list outside palette colorOf hnd hmaps hinj
  rw [hlen, hpal_len] at hle
  exact hle

/-! ## Lemma 3: Johnson-Graph Adjacent Differently-Labeled Pair -/

theorem johnson_adjacent_pair_aux {n k q : Nat} (ell : KVertex n k -> Fin q) :
    ∀ d : Nat, ∀ A B : KVertex n k,
      Subset.card (Subset.sdiff A.1 B.1) = d -> ell A ≠ ell B ->
      ∃ X1 X2 : KVertex n k, ell X1 ≠ ell X2 ∧
        Subset.card (Subset.union X1.1 X2.1) = k + 1 := by
  intro d
  induction d with
  | zero =>
    intro A B hsd hne
    have hsub : Subset.Sub A.1 B.1 := by
      intro i hiA
      cases hiB : B.1 i
      · have hpos : 0 < Subset.card (Subset.sdiff A.1 B.1) := by
          have h1 : Subset.card (Subset.singleton i) ≤ Subset.card (Subset.sdiff A.1 B.1) :=
            Subset.card_le_of_sub (fun j hj => by
              simp [Subset.singleton] at hj; subst hj; simp [Subset.sdiff, hiA, hiB])
          rw [Subset.card_singleton] at h1
          omega
        omega
      · rfl
    have heq : A = B := Subtype.ext (Subset.eq_of_sub_of_card_le hsub (by rw [A.2, B.2]; exact Nat.le_refl k))
    exact absurd (congrArg ell heq) hne
  | succ d' ih =>
    intro A B hsd hne
    cases d' with
    | zero =>
      refine ⟨A, B, hne, ?_⟩
      have hu := Subset.card_union_eq_card_add_sdiff B.1 A.1
      rw [B.2, hsd] at hu
      have hcomm : Subset.union A.1 B.1 = Subset.union B.1 A.1 := by
        apply Subset.ext; intro i; exact Bool.or_comm (A.1 i) (B.1 i)
      rw [hcomm, hu]
    | succ d'' =>
      obtain ⟨a, ha⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (Subset.sdiff A.1 B.1))
      simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at ha
      have hsd_BA : Subset.card (Subset.sdiff B.1 A.1) = d'' + 2 := by
        have h1 := Subset.card_sdiff_add_card_inter A.1 B.1
        have h2 := Subset.card_sdiff_add_card_inter B.1 A.1
        have hcomm : Subset.inter A.1 B.1 = Subset.inter B.1 A.1 := by
          apply Subset.ext; intro i; exact Bool.and_comm (A.1 i) (B.1 i)
        rw [hcomm, A.2] at h1
        rw [B.2] at h2
        omega
      obtain ⟨b, hb⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (Subset.sdiff B.1 A.1))
      simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hb
      let Cs : Subset n := Subset.insert b (Subset.erase a A.1)
      have hb_not_erase : Subset.erase a A.1 b = false := by
        simp [Subset.erase, hb.2]
      have hC_card : Subset.card Cs = k := by
        dsimp only [Cs]
        rw [Subset.card_insert_of_not_mem hb_not_erase]
        have := Subset.card_erase_of_mem ha.1
        rw [A.2] at this
        omega
      let C : KVertex n k := ⟨Cs, hC_card⟩
      have hAC_union : Subset.card (Subset.union A.1 C.1) = k + 1 := by
        have heq : Subset.union A.1 C.1 = Subset.insert b A.1 := by
          apply Subset.ext; intro i
          simp only [Subset.union, C, Cs, Subset.insert, Subset.erase]
          by_cases hia : i = a
          · subst hia; simp [ha.1]
          · simp only [hia, decide_false, Bool.not_false, Bool.true_and]
            cases A.1 i <;> cases decide (i = b) <;> rfl
        rw [heq, Subset.card_insert_of_not_mem hb.2, A.2]
      by_cases hAC : ell A = ell C
      · have hCB : ell C ≠ ell B := fun heq => hne (hAC.trans heq)
        have hsd_CB : Subset.card (Subset.sdiff C.1 B.1) = d'' + 1 := by
          have heq : Subset.sdiff C.1 B.1 = Subset.erase a (Subset.sdiff A.1 B.1) := by
            apply Subset.ext; intro i
            simp only [Subset.sdiff, C, Cs, Subset.insert, Subset.erase]
            by_cases hib : i = b
            · subst hib; simp [hb.1]
            · by_cases hia : i = a
              · subst hia; simp [hib]
              · simp [hib, hia]
          rw [heq]
          have ha_sd : Subset.sdiff A.1 B.1 a = true := by simp [Subset.sdiff, ha.1, ha.2]
          have := Subset.card_erase_of_mem ha_sd
          omega
        exact ih C B hsd_CB hCB
      · exact ⟨A, C, hAC, hAC_union⟩

theorem johnson_adjacent_pair {n k q : Nat} (ell : KVertex n k -> Fin q)
    (A B : KVertex n k) (hne : ell A ≠ ell B) :
    ∃ X1 X2 : KVertex n k, ell X1 ≠ ell X2 ∧
      Subset.card (Subset.union X1.1 X2.1) = k + 1 :=
  johnson_adjacent_pair_aux ell (Subset.card (Subset.sdiff A.1 B.1)) A B rfl hne

/-! ## Constructive representative selection and union bounds -/

def pickRepForLabel {n k q : Nat} (ell : KVertex n k -> Fin q)
    (hsurj : ∀ j : Fin q, ∃ X : KVertex n k, ell X = j) (j : Fin q) :
    { X : KVertex n k // ell X = j } :=
  match hfind : (allKVertices n k).find? (fun X => decide (ell X = j)) with
  | some X =>
    ⟨X, by
      have h := List.find?_some hfind
      simp only [decide_eq_true_eq] at h
      exact h⟩
  | none =>
    False.elim (by
      obtain ⟨X, hX⟩ := hsurj j
      have h := List.find?_eq_none.mp hfind X (mem_allKVertices X)
      simp [hX] at h)

theorem length_finRange_filter_ne_one {q : Nat} (c1 : Fin q) :
    ((List.finRange q).filter (fun j => decide (j ≠ c1))).length = q - 1 := by
  have h := length_filter_ne_of_mem (List.finRange q) c1 (List.nodup_finRange q) (List.mem_finRange c1)
  rw [List.length_finRange] at h
  omega

theorem length_finRange_filter_ne_two {q : Nat} (c1 c2 : Fin q) (hne : c1 ≠ c2) :
    ((List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2))).length = q - 2 := by
  have hfilt : (List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2)) =
      ((List.finRange q).filter (fun j => decide (j ≠ c1))).filter (fun j => decide (j ≠ c2)) := by
    rw [List.filter_filter]
    congr 1; funext j
    by_cases h1 : j = c1 <;> by_cases h2 : j = c2 <;> simp [h1, h2]
  rw [hfilt]
  have hnd1 : ((List.finRange q).filter (fun j => decide (j ≠ c1))).Nodup :=
    (List.nodup_finRange q).filter _
  have hm2 : c2 ∈ (List.finRange q).filter (fun j => decide (j ≠ c1)) :=
    List.mem_filter.mpr ⟨List.mem_finRange c2, by simp [hne.symm]⟩
  have h2 := length_filter_ne_of_mem _ c2 hnd1 hm2
  rw [length_finRange_filter_ne_one c1] at h2
  have hq2 : 2 ≤ q := by
    have h1 := c1.isLt; have h2' := c2.isLt
    have hv : c1.val ≠ c2.val := fun heq => hne (Fin.ext heq)
    omega
  omega

theorem length_finRange_filter_ne_three {q : Nat} (c1 c2 c3 : Fin q)
    (h12 : c1 ≠ c2) (h31 : c3 ≠ c1) (h32 : c3 ≠ c2) :
    ((List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3))).length = q - 3 := by
  have hfilt : (List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3)) =
      ((List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2))).filter (fun j => decide (j ≠ c3)) := by
    rw [List.filter_filter]
    congr 1; funext j
    by_cases a : j = c1 <;> by_cases b : j = c2 <;> by_cases c : j = c3 <;> simp [a, b, c]
  rw [hfilt]
  have hnd2 : ((List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2))).Nodup :=
    (List.nodup_finRange q).filter _
  have hm3 : c3 ∈ (List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2)) :=
    List.mem_filter.mpr ⟨List.mem_finRange c3, by simp [h31, h32]⟩
  have h3 := length_filter_ne_of_mem _ c3 hnd2 hm3
  rw [length_finRange_filter_ne_two c1 c2 h12] at h3
  have hq3 : 3 ≤ q := by
    have hv1 := c1.isLt; have hv2 := c2.isLt; have hv3 := c3.isLt
    have e12 : c1.val ≠ c2.val := fun h => h12 (Fin.ext h)
    have e31 : c3.val ≠ c1.val := fun h => h31 (Fin.ext h)
    have e32 : c3.val ≠ c2.val := fun h => h32 (Fin.ext h)
    omega
  omega

/-- Bound `card (unionFin fs)` by splitting off two indices `c1 ≠ c2`. -/
theorem card_unionFin_le_pair_plus_rest {n k q : Nat} (fs : Fin q -> Subset n)
    (c1 c2 : Fin q) (hne : c1 ≠ c2) (hcard : ∀ j, Subset.card (fs j) = k) :
    Subset.card (unionFin fs) ≤
      Subset.card (Subset.union (fs c1) (fs c2)) + (q - 2) * k := by
  let rest : Subset n :=
    fun i => ((List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2))).any (fun j => fs j i)
  have hsub : Subset.Sub (unionFin fs) (Subset.union (Subset.union (fs c1) (fs c2)) rest) := by
    intro i hi
    obtain ⟨j, hj⟩ := (mem_unionFin fs i).mp hi
    by_cases h1 : j = c1
    · subst h1; simp [Subset.union, hj]
    · by_cases h2 : j = c2
      · subst h2; simp [Subset.union, hj]
      · simp only [Subset.union, Bool.or_eq_true]
        right
        dsimp only [rest]
        rw [List.any_eq_true]
        exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h1, h2]⟩, hj⟩
  have hle1 := Subset.card_le_of_sub hsub
  have hle2 := Subset.card_union_le (Subset.union (fs c1) (fs c2)) rest
  have hrest_le : Subset.card rest ≤ (q - 2) * k := by
    let l := (List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2))
    have h1 : rest = (fun i => (l.map fs).any (fun s => s i)) := by
      apply Subset.ext; intro i
      dsimp only [rest, l]
      rw [List.any_map]; rfl
    rw [h1]
    have hle := card_unionList_le (l.map fs)
    rw [List.map_map] at hle
    have hmap : l.map (Subset.card ∘ fs) = l.map (fun _ => k) := by
      apply List.map_congr_left
      intro j _; exact hcard j
    rw [hmap, sum_const_eq_mul, length_finRange_filter_ne_two c1 c2 hne] at hle
    exact hle
  omega

/-- Bound `card (unionFin fs)` when index `r` is covered by the remaining `q - 1` indices. -/
theorem card_unionFin_le_drop_one {n k q : Nat} (fs : Fin q -> Subset n)
    (r : Fin q) (hcard : ∀ j, j ≠ r -> Subset.card (fs j) = k)
    (hcov : Subset.Sub (fs r) (fun i => ((List.finRange q).filter (fun j => decide (j ≠ r))).any (fun j => fs j i))) :
    Subset.card (unionFin fs) ≤ (q - 1) * k := by
  let l := (List.finRange q).filter (fun j => decide (j ≠ r))
  let rest : Subset n := fun i => l.any (fun j => fs j i)
  have hsub : Subset.Sub (unionFin fs) rest := by
    intro i hi
    obtain ⟨j, hj⟩ := (mem_unionFin fs i).mp hi
    by_cases hjr : j = r
    · subst hjr; exact hcov i hj
    · dsimp only [rest, l]
      rw [List.any_eq_true]
      exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hjr]⟩, hj⟩
  have hle1 := Subset.card_le_of_sub hsub
  have h1 : rest = (fun i => (l.map fs).any (fun s => s i)) := by
    apply Subset.ext; intro i
    dsimp only [rest]; rw [List.any_map]; rfl
  rw [h1] at hle1
  have hle2 := card_unionList_le (l.map fs)
  rw [List.map_map] at hle2
  have hmap : l.map (Subset.card ∘ fs) = l.map (fun _ => k) := by
    apply List.map_congr_left
    intro j hj
    have hjne : j ≠ r := by
      have := (List.mem_filter.mp hj).2; simp at this; exact this
    exact hcard j hjne
  rw [hmap, sum_const_eq_mul, length_finRange_filter_ne_one r] at hle2
  exact Nat.le_trans hle1 hle2

/-- Standard union bound `|W| ≤ (q - 1) * k + 1` for any `q ≥ 2` and surjective `ell`. -/
theorem label_union_bound_q_ge_2 {n k q : Nat} (hq : 2 ≤ q)
    (ell : KVertex n k -> Fin q)
    (hsurj : ∀ j : Fin q, ∃ X : KVertex n k, ell X = j) :
    ∃ xs : Fin q -> KVertex n k,
      (∀ j : Fin q, ell (xs j) = j) ∧
      Subset.card (unionFin (fun j => (xs j).1)) ≤ (q - 1) * k + 1 := by
  let j0 : Fin q := ⟨0, by omega⟩
  let j1 : Fin q := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; simp [j0, j1] at this
  let A := (pickRepForLabel ell hsurj j0).1
  let B := (pickRepForLabel ell hsurj j1).1
  have hAB : ell A ≠ ell B := by
    rw [(pickRepForLabel ell hsurj j0).2, (pickRepForLabel ell hsurj j1).2]
    exact hj01
  obtain ⟨X1, X2, hXne, hXunion⟩ := johnson_adjacent_pair ell A B hAB
  let c1 := ell X1
  let c2 := ell X2
  let xs : Fin q -> KVertex n k := fun j =>
    if j = c1 then X1
    else if j = c2 then X2
    else (pickRepForLabel ell hsurj j).1
  have hxs_ell : ∀ j : Fin q, ell (xs j) = j := by
    intro j
    dsimp only [xs]
    by_cases h1 : j = c1
    · subst h1; simp [c1]
    · by_cases h2 : j = c2
      · subst h2; simp [h1, c2]
      · simp [h1, h2, (pickRepForLabel ell hsurj j).2]
  have hle := card_unionFin_le_pair_plus_rest (fun j => (xs j).1) c1 c2 hXne (fun j => (xs j).2)
  have hxs1 : xs c1 = X1 := by simp [xs]
  have hxs2 : xs c2 = X2 := by
    have h21 : c2 ≠ c1 := hXne.symm
    simp [xs, h21]
  rw [hxs1, hxs2, hXunion] at hle
  refine ⟨xs, hxs_ell, ?_⟩
  have hmul : k + 1 + (q - 2) * k = (q - 1) * k + 1 := by
    have hq2 : q - 1 = (q - 2) + 1 := by omega
    rw [hq2, Nat.add_mul, Nat.one_mul]
    omega
  omega

/-! ## Sharp Union Bound `|W| ≤ (q - 1) * k` for ALL `k ≥ 2, q ≥ 3` -/

theorem tight_label_union_bound {n k q : Nat} (hk : 2 ≤ k) (hq : 3 ≤ q)
    (ell : KVertex n k -> Fin q)
    (hsurj : ∀ j : Fin q, ∃ X : KVertex n k, ell X = j) :
    ∃ xs : Fin q -> KVertex n k,
      (∀ j : Fin q, ell (xs j) = j) ∧
      Subset.card (unionFin (fun j => (xs j).1)) ≤ (q - 1) * k := by
  let j0 : Fin q := ⟨0, by omega⟩
  let j1 : Fin q := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; simp [j0, j1] at this
  let A := (pickRepForLabel ell hsurj j0).1
  let B := (pickRepForLabel ell hsurj j1).1
  have hAB : ell A ≠ ell B := by
    rw [(pickRepForLabel ell hsurj j0).2, (pickRepForLabel ell hsurj j1).2]
    exact hj01
  obtain ⟨X1, X2, hXne, hXunion⟩ := johnson_adjacent_pair ell A B hAB
  let c1 := ell X1
  let c2 := ell X2
  let xs : Fin q -> KVertex n k := fun j =>
    if j = c1 then X1
    else if j = c2 then X2
    else (pickRepForLabel ell hsurj j).1
  have hxs_ell : ∀ j : Fin q, ell (xs j) = j := by
    intro j
    dsimp only [xs]
    by_cases h1 : j = c1
    · subst h1; simp [c1]
    · by_cases h2 : j = c2
      · subst h2; simp [h1, c2]
      · simp [h1, h2, (pickRepForLabel ell hsurj j).2]
  have hxs1 : xs c1 = X1 := by simp [xs]
  have hxs2 : xs c2 = X2 := by
    have h21 : c2 ≠ c1 := hXne.symm
    simp [xs, h21]
  have hlen_rem : 0 < ((List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2))).length := by
    rw [length_finRange_filter_ne_two c1 c2 hXne]; omega
  obtain ⟨c3, hc3_mem⟩ : ∃ c3, c3 ∈ (List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2)) := by
    cases hlst : (List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2)) with
    | nil => rw [hlst] at hlen_rem; simp at hlen_rem
    | cons a _ => exact ⟨a, List.mem_cons_self⟩
  have ⟨hc3_ne1, hc3_ne2⟩ : c3 ≠ c1 ∧ c3 ≠ c2 := by
    have := (List.mem_filter.mp hc3_mem).2; simp at this; exact this
  let X3 := xs c3
  let U12 := Subset.union X1.1 X2.1
  let l3 := (List.finRange q).filter (fun j => decide (j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3))
  have hl3_len : l3.length = q - 3 :=
    length_finRange_filter_ne_three c1 c2 c3 hXne hc3_ne1 hc3_ne2
  by_cases hmeet : 0 < Subset.card (Subset.inter U12 X3.1)
  · refine ⟨xs, hxs_ell, ?_⟩
    have hcard_123 : Subset.card (Subset.union U12 X3.1) ≤ 2 * k := by
      have h1 := Subset.card_union_add_card_inter U12 X3.1
      have hU : Subset.card U12 = k + 1 := hXunion
      have h3 : Subset.card X3.1 = k := X3.2
      omega
    let rest3 : Subset n := fun i => l3.any (fun j => (xs j).1 i)
    have hsub : Subset.Sub (unionFin (fun j => (xs j).1)) (Subset.union (Subset.union U12 X3.1) rest3) := by
      intro i hi
      obtain ⟨j, hj⟩ := (mem_unionFin (fun j => (xs j).1) i).mp hi
      by_cases h1 : j = c1
      · subst h1; rw [hxs1] at hj; simp [Subset.union, U12, hj]
      · by_cases h2 : j = c2
        · subst h2; rw [hxs2] at hj; simp [Subset.union, U12, hj]
        · by_cases h3 : j = c3
          · subst h3; simp [Subset.union, X3, hj]
          · simp only [Subset.union, Bool.or_eq_true]
            right
            dsimp only [rest3, l3]
            rw [List.any_eq_true]
            exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h1, h2, h3]⟩, hj⟩
    have hrest_le : Subset.card rest3 ≤ (q - 3) * k := by
      have h1 : rest3 = (fun i => (l3.map (fun j => (xs j).1)).any (fun s => s i)) := by
        apply Subset.ext; intro i; dsimp only [rest3]; rw [List.any_map]; rfl
      rw [h1]
      have hle := card_unionList_le (l3.map (fun j => (xs j).1))
      rw [List.map_map] at hle
      have hmap : l3.map (Subset.card ∘ fun j => (xs j).1) = l3.map (fun _ => k) := by
        apply List.map_congr_left; intro j _; exact (xs j).2
      rw [hmap, sum_const_eq_mul, hl3_len] at hle
      exact hle
    have hle1 := Subset.card_le_of_sub hsub
    have hle2 := Subset.card_union_le (Subset.union U12 X3.1) rest3
    have hmul : 2 * k + (q - 3) * k = (q - 1) * k := by
      have : q - 1 = 2 + (q - 3) := by omega
      rw [this, Nat.add_mul]
    omega
  · have hdisj : Subset.Disj U12 X3.1 := by
      intro i hiU
      cases hi3 : X3.1 i
      · rfl
      · have hpos : 0 < Subset.card (Subset.inter U12 X3.1) := by
          have h1 : Subset.card (Subset.singleton i) ≤ Subset.card (Subset.inter U12 X3.1) :=
            Subset.card_le_of_sub (fun j hj => by
              simp [Subset.singleton] at hj; subst hj; simp [Subset.inter, hiU, hi3])
          rw [Subset.card_singleton] at h1; omega
        exact absurd hpos hmeet
    obtain ⟨w, hw3⟩ := Subset.exists_mem_of_card_pos (by rw [X3.2]; omega)
    let I := Subset.inter X1.1 X2.1
    have hI_card : Subset.card I = k - 1 := by
      have h := Subset.card_union_add_card_inter X1.1 X2.1
      rw [X1.2, X2.2] at h
      have hu : Subset.card (Subset.union X1.1 X2.1) = k + 1 := hXunion
      show Subset.card (Subset.inter X1.1 X2.1) = k - 1
      omega
    have hw_not_U12 : U12 w = false := Subset.disj_symm hdisj w hw3
    have hw_not_I : I w = false := by
      cases hIw : I w
      · rfl
      · simp only [I, Subset.inter, Bool.and_eq_true] at hIw
        have : U12 w = true := by simp [U12, Subset.union, hIw.1]
        rw [hw_not_U12] at this; cases this
    let Ys : Subset n := Subset.insert w I
    have hY_card : Subset.card Ys = k := by
      dsimp only [Ys]
      rw [Subset.card_insert_of_not_mem hw_not_I, hI_card]
      omega
    let Y : KVertex n k := ⟨Ys, hY_card⟩
    let r := ell Y
    let xs' : Fin q -> KVertex n k := fun j => if j = r then Y else xs j
    have hxs'_ell : ∀ j : Fin q, ell (xs' j) = j := by
      intro j
      dsimp only [xs']
      by_cases hjr : j = r
      · subst hjr; simp [r]
      · simp [hjr, hxs_ell j]
    refine ⟨xs', hxs'_ell, ?_⟩
    by_cases hr1 : r = c1
    · refine card_unionFin_le_drop_one (fun j => (xs' j).1) r (fun j _ => (xs' j).2) ?_
      intro i hi
      have hxsr : xs' r = Y := by simp [xs']
      rw [hxsr] at hi
      simp only [Y, Ys, Subset.insert, I, Subset.inter, Bool.or_eq_true, decide_eq_true_eq,
        Bool.and_eq_true] at hi
      rw [List.any_eq_true]
      cases hi with
      | inl hiw =>
        subst hiw
        have hc3r : c3 ≠ r := by rw [hr1]; exact hc3_ne1
        refine ⟨c3, List.mem_filter.mpr ⟨List.mem_finRange c3, by simp [hc3r]⟩, ?_⟩
        simp [xs', hc3r, X3, hw3]
      | inr hiI =>
        have hc2r : c2 ≠ r := by rw [hr1]; exact hXne.symm
        refine ⟨c2, List.mem_filter.mpr ⟨List.mem_finRange c2, by simp [hc2r]⟩, ?_⟩
        simp [xs', hc2r, hxs2, hiI.2]
    · by_cases hr2 : r = c2
      · refine card_unionFin_le_drop_one (fun j => (xs' j).1) r (fun j _ => (xs' j).2) ?_
        intro i hi
        have hxsr : xs' r = Y := by simp [xs']
        rw [hxsr] at hi
        simp only [Y, Ys, Subset.insert, I, Subset.inter, Bool.or_eq_true, decide_eq_true_eq,
          Bool.and_eq_true] at hi
        rw [List.any_eq_true]
        cases hi with
        | inl hiw =>
          subst hiw
          have hc3r : c3 ≠ r := by rw [hr2]; exact hc3_ne2
          refine ⟨c3, List.mem_filter.mpr ⟨List.mem_finRange c3, by simp [hc3r]⟩, ?_⟩
          simp [xs', hc3r, X3, hw3]
        | inr hiI =>
          have hc1r : c1 ≠ r := by rw [hr2]; exact hXne
          refine ⟨c1, List.mem_filter.mpr ⟨List.mem_finRange c1, by simp [hc1r]⟩, ?_⟩
          simp [xs', hc1r, hxs1, hiI.1]
      · by_cases hr3 : r = c3
        · let rest3 : Subset n := fun i => l3.any (fun j => (xs' j).1 i)
          have hsub : Subset.Sub (unionFin (fun j => (xs' j).1))
              (Subset.union (Subset.insert w U12) rest3) := by
            intro i hi
            obtain ⟨j, hj⟩ := (mem_unionFin (fun j => (xs' j).1) i).mp hi
            by_cases h1 : j = c1
            · subst h1
              have hc1r : c1 ≠ r := Ne.symm hr1
              have hval : xs' c1 = X1 := by simp [xs', hc1r, hxs1]
              rw [hval] at hj; simp [Subset.union, Subset.insert, U12, hj]
            · by_cases h2 : j = c2
              · subst h2
                have hc2r : c2 ≠ r := Ne.symm hr2
                have hval : xs' c2 = X2 := by simp [xs', hc2r, hxs2]
                rw [hval] at hj; simp [Subset.union, Subset.insert, U12, hj]
              · by_cases h3 : j = c3
                · subst h3
                  have hval : xs' j = Y := by simp [xs', hr3]
                  rw [hval] at hj
                  simp only [Y, Ys, Subset.insert, I, Subset.inter, Bool.or_eq_true,
                    decide_eq_true_eq, Bool.and_eq_true] at hj
                  cases hj with
                  | inl hiw => subst hiw; simp [Subset.union, Subset.insert]
                  | inr hiI => simp [Subset.union, Subset.insert, U12, hiI.1]
                · simp only [Subset.union, Bool.or_eq_true]
                  right
                  dsimp only [rest3, l3]
                  rw [List.any_eq_true]
                  exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h1, h2, h3]⟩, hj⟩
          have hrest_le : Subset.card rest3 ≤ (q - 3) * k := by
            have h1 : rest3 = (fun i => (l3.map (fun j => (xs' j).1)).any (fun s => s i)) := by
              apply Subset.ext; intro i; dsimp only [rest3]; rw [List.any_map]; rfl
            rw [h1]
            have hle := card_unionList_le (l3.map (fun j => (xs' j).1))
            rw [List.map_map] at hle
            have hmap : l3.map (Subset.card ∘ fun j => (xs' j).1) = l3.map (fun _ => k) := by
              apply List.map_congr_left; intro j _; exact (xs' j).2
            rw [hmap, sum_const_eq_mul, hl3_len] at hle
            exact hle
          have hle1 := Subset.card_le_of_sub hsub
          have hle2 := Subset.card_union_le (Subset.insert w U12) rest3
          have hins : Subset.card (Subset.insert w U12) = k + 2 := by
            rw [Subset.card_insert_of_not_mem hw_not_U12]
            have hU : Subset.card U12 = k + 1 := hXunion
            omega
          have hmul : k + 2 + (q - 3) * k ≤ (q - 1) * k := by
            have : q - 1 = 2 + (q - 3) := by omega
            rw [this, Nat.add_mul]
            omega
          omega
        · refine card_unionFin_le_drop_one (fun j => (xs' j).1) r (fun j _ => (xs' j).2) ?_
          intro i hi
          have hxsr : xs' r = Y := by simp [xs']
          rw [hxsr] at hi
          simp only [Y, Ys, Subset.insert, I, Subset.inter, Bool.or_eq_true, decide_eq_true_eq,
            Bool.and_eq_true] at hi
          rw [List.any_eq_true]
          cases hi with
          | inl hiw =>
            subst hiw
            have hc3r : c3 ≠ r := Ne.symm hr3
            refine ⟨c3, List.mem_filter.mpr ⟨List.mem_finRange c3, by simp [hc3r]⟩, ?_⟩
            simp [xs', hc3r, X3, hw3]
          | inr hiI =>
            have hc1r : c1 ≠ r := Ne.symm hr1
            refine ⟨c1, List.mem_filter.mpr ⟨List.mem_finRange c1, by simp [hc1r]⟩, ?_⟩
            simp [xs', hc1r, hxs1, hiI.1]

/-! ## Main General-`k`, General-`q` Partial-to-Full Transfer Theorems -/

/-- General `q ≥ 2` transfer (using `|W| ≤ (q - 1) * k + 1`). -/
theorem partial_to_full_transfer_q_ge_2 {n k q : Nat}
    (hq : 2 ≤ q) (hbinom : q < choose (n - ((q - 1) * k + 1)) k)
    (hno_part : ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k (q - 1) c) :
    ¬ ∃ c : KVertex n k -> Nat, IsFullCFON n k q c := by
  intro ⟨c, hc⟩
  obtain ⟨ell, hell⟩ := exists_witness_label_map hc (by omega)
  have hsurj := label_surjective_of_no_partial hc hell hno_part
  obtain ⟨xs, hxs, hcard⟩ := label_union_bound_q_ge_2 hq ell hsurj
  have hout := outside_k_set_bound hc hell xs hxs
  have hmono : choose (n - ((q - 1) * k + 1)) k ≤
      choose (n - Subset.card (unionFin (fun j => (xs j).1))) k :=
    choose_mono_left (by omega)
  omega

/-- Sharp general `k ≥ 2, q ≥ 3` transfer (using `|W| ≤ (q - 1) * k`). -/
theorem partial_to_full_transfer_sharp {n k q : Nat}
    (hk : 2 ≤ k) (hq : 3 ≤ q) (hbinom : q < choose (n - (q - 1) * k) k)
    (hno_part : ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k (q - 1) c) :
    ¬ ∃ c : KVertex n k -> Nat, IsFullCFON n k q c := by
  intro ⟨c, hc⟩
  obtain ⟨ell, hell⟩ := exists_witness_label_map hc (by omega)
  have hsurj := label_surjective_of_no_partial hc hell hno_part
  obtain ⟨xs, hxs, hcard⟩ := tight_label_union_bound hk hq ell hsurj
  have hout := outside_k_set_bound hc hell xs hxs
  have hmono : choose (n - (q - 1) * k) k ≤
      choose (n - Subset.card (unionFin (fun j => (xs j).1))) k :=
    choose_mono_left (by omega)
  omega

/-- **Main General-`k` Quadratic Conditional Transfer Theorem:**
For ALL `k ≥ 2` and ALL `n ≥ k^2 + k + 2`:
`P(n, k) ≥ k + 1` implies `F(n, k) ≥ k + 2`. -/
theorem partial_to_full_transfer_general {n k : Nat}
    (hk : 2 ≤ k) (hn : k * k + k + 2 ≤ n)
    (hno_part : ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k k c) :
    ¬ ∃ c : KVertex n k -> Nat, IsFullCFON n k (k + 1) c := by
  refine partial_to_full_transfer_sharp hk (by omega) ?_ (by simpa using hno_part)
  have hsub : k + 2 ≤ n - (k + 1 - 1) * k := by
    have : (k + 1 - 1) * k = k * k := by simp
    rw [this]; omega
  have h1 := choose_add_two_gt k (by omega)
  have h2 := choose_mono_left (k := k) hsub
  omega

/-- Corollary for `k = 3`: for ALL `n ≥ 14`, `P(n, 3) ≥ 4 -> F(n, 3) ≥ 5`. -/
theorem transfer_k3_n14 {n : Nat} (hn : 14 ≤ n)
    (hno_part : ¬ ∃ c : KVertex n 3 -> Nat, IsPartialCFON n 3 3 c) :
    ¬ ∃ c : KVertex n 3 -> Nat, IsFullCFON n 3 4 c :=
  partial_to_full_transfer_general (k := 3) (by omega) (by omega) hno_part

/-- Corollary for `k = 4`: for ALL `n ≥ 22`, `P(n, 4) ≥ 5 -> F(n, 4) ≥ 6`. -/
theorem transfer_k4_n22 {n : Nat} (hn : 22 ≤ n)
    (hno_part : ¬ ∃ c : KVertex n 4 -> Nat, IsPartialCFON n 4 4 c) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsFullCFON n 4 5 c :=
  partial_to_full_transfer_general (k := 4) (by omega) (by omega) hno_part

/-- Corollary for `k = 4, q = 2`: for ALL `n ≥ 10`, `P(n, 4) ≥ 2 -> F(n, 4) ≥ 3`. -/
theorem transfer_k4_q2 {n : Nat} (hn : 10 ≤ n)
    (hno_part : ¬ ∃ c : KVertex n 4 -> Nat, IsPartialCFON n 4 1 c) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsFullCFON n 4 2 c := by
  refine partial_to_full_transfer_q_ge_2 (by omega) ?_ (by simpa using hno_part)
  have h5 : choose 5 4 = 5 := by decide
  have hmono : choose 5 4 ≤ choose (n - ((2 - 1) * 4 + 1)) 4 := choose_mono_left (by omega)
  omega

/-- Corollary for `k = 4, q = 4`: for ALL `n ≥ 17`, `P(n, 4) ≥ 4 -> F(n, 4) ≥ 5`. -/
theorem transfer_k4_q4 {n : Nat} (hn : 17 ≤ n)
    (hno_part : ¬ ∃ c : KVertex n 4 -> Nat, IsPartialCFON n 4 3 c) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsFullCFON n 4 4 c := by
  refine partial_to_full_transfer_sharp (by omega) (by omega) ?_ (by simpa using hno_part)
  have h5 : choose 5 4 = 5 := by decide
  have hmono : choose 5 4 ≤ choose (n - (4 - 1) * 4) 4 := choose_mono_left (by omega)
  omega

/-! ## General-`k`, `q = 3` Exact Missing-Label / Divisibility Transfer -/

/-- Double-counting identity: if every `k`-subset extending a `(k - 1)`-subset `T`
has the same unique witness color `col`, then `(n - 2 * k + 1) ∣ k`. -/
theorem divisibility_of_monochromatic_star {n k q : Nat}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {c : KVertex n k -> Nat} {col : Nat}
    (T : Subset n) (hT : Subset.card T = k - 1)
    (hstar : ∀ (x : Fin n) (hx : T x = false),
      HasUniqueWitness c q ⟨Subset.insert x T, by rw [Subset.card_insert_of_not_mem hx, hT]; omega⟩ col) :
    (n - 2 * k + 1) ∣ k := by
  let B : List (KVertex n k) :=
    (allKVertices n k).filter (fun Y => decide (Subset.Disj T Y.1 ∧ c Y = col))
  let Xlist : List (Fin n) := (List.finRange n).filter (fun x => !T x)
  have hXlen : Xlist.length = n - (k - 1) := by
    unfold Xlist
    rw [Subset.length_filter_eq_countP]
    have hc := Subset.card_compl_add T
    have h1 : (List.finRange n).countP (fun x => !T x) = Subset.card (Subset.compl T) := rfl
    rw [h1]
    omega
  let countForX : Fin n -> Nat := fun x => B.countP (fun Y => !Y.1 x)
  let countForY : KVertex n k -> Nat := fun Y => Xlist.countP (fun x => !Y.1 x)
  have hfubini : ∀ (l1 : List (Fin n)) (l2 : List (KVertex n k)),
      (l1.map (fun x => l2.countP (fun Y => !Y.1 x))).sum =
      (l2.map (fun Y => l1.countP (fun x => !Y.1 x))).sum := by
    intro l1 l2
    induction l1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.countP_nil]
      rw [sum_const_eq_mul]; simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction l2 with
      | nil => simp
      | cons b tl2 ih2 =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons] at ih2 ⊢
        cases b.1 a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hsum_eq := hfubini Xlist B
  have hLHS : (Xlist.map countForX).sum = Xlist.length := by
    have hmap : Xlist.map countForX = Xlist.map (fun _ => 1) := by
      apply List.map_congr_left
      intro x hx
      have hxT : T x = false := by
        have := (List.mem_filter.mp hx).2; simp at this; exact this
      let Xx : KVertex n k := ⟨Subset.insert x T, by rw [Subset.card_insert_of_not_mem hxT, hT]; omega⟩
      obtain ⟨_, _, Y0, hXY0, hcY0, huniq⟩ := hstar x hxT
      have hB_nd : B.Nodup := (nodup_allKVertices n k).filter _
      dsimp only [countForX]
      rw [countP_eq_one_iff B (fun Y => !Y.1 x) hB_nd]
      have hY0_disjT : Subset.Disj T Y0.1 := fun i hiT =>
        hXY0 i (by simp [Subset.insert, hiT])
      have hY0_notx : Y0.1 x = false := hXY0 x (by simp [Subset.insert])
      have hY0_B : Y0 ∈ B :=
        List.mem_filter.mpr ⟨mem_allKVertices Y0, by simp [hY0_disjT, hcY0]⟩
      refine ⟨Y0, hY0_B, by simp [hY0_notx], ?_⟩
      intro Z hZB hZx
      simp only [Bool.not_eq_true'] at hZx
      have hZcond := (List.mem_filter.mp hZB).2
      simp only [decide_eq_true_eq] at hZcond
      have hXZ : KAdj Xx Z := by
        intro i hi
        simp only [Xx, Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hi
        cases hi with
        | inl hix => subst hix; exact hZx
        | inr hiT => exact hZcond.1 i hiT
      exact huniq Z hXZ hZcond.2
    rw [hmap, sum_const_eq_mul, Nat.mul_one]
  have hRHS : (B.map countForY).sum = B.length * (n - 2 * k + 1) := by
    have hmap : B.map countForY = B.map (fun _ => n - 2 * k + 1) := by
      apply List.map_congr_left
      intro Y hYB
      have hYcond := (List.mem_filter.mp hYB).2
      simp only [decide_eq_true_eq] at hYcond
      dsimp only [countForY, Xlist]
      rw [← Subset.length_filter_eq_countP, List.filter_filter, Subset.length_filter_eq_countP]
      have heq : (fun x => !Y.1 x && !T x) = Subset.compl (Subset.union T Y.1) := by
        apply Subset.ext; intro i
        simp [Subset.compl, Subset.union, Bool.not_or, Bool.and_comm]
      rw [heq]
      have hcomp := Subset.card_compl_add (Subset.union T Y.1)
      have hunion := Subset.card_union_of_disj hYcond.1
      rw [hT, Y.2] at hunion
      have h1 : (List.finRange n).countP (Subset.compl (Subset.union T Y.1)) =
          Subset.card (Subset.compl (Subset.union T Y.1)) := rfl
      rw [h1]
      omega
    rw [hmap, sum_const_eq_mul]
  rw [hLHS, hRHS, hXlen] at hsum_eq
  have hBpos : 1 ≤ B.length := by
    cases hbl : B.length with
    | zero => rw [hbl] at hsum_eq; simp at hsum_eq; omega
    | succ _ => omega
  refine ⟨B.length - 1, ?_⟩
  have h1 : (B.length - 1) * (n - 2 * k + 1) + (n - 2 * k + 1) = B.length * (n - 2 * k + 1) := by
    have hBeq : B.length = (B.length - 1) + 1 := by omega
    calc (B.length - 1) * (n - 2 * k + 1) + (n - 2 * k + 1)
        = (B.length - 1) * (n - 2 * k + 1) + 1 * (n - 2 * k + 1) := by rw [Nat.one_mul]
      _ = ((B.length - 1) + 1) * (n - 2 * k + 1) := by rw [← Nat.add_mul]
      _ = B.length * (n - 2 * k + 1) := by rw [← hBeq]
  have h2 : (B.length - 1) * (n - 2 * k + 1) = k := by omega
  rw [Nat.mul_comm, h2]

theorem sub_insert4 {n : Nat} {u v p1 p2 p3 p4 : Fin n} {S : Subset n}
    (hu : u = p1 ∨ u = p2 ∨ u = p3 ∨ u = p4)
    (hv : v = p1 ∨ v = p2 ∨ v = p3 ∨ v = p4) :
    Subset.Sub (Subset.insert u (Subset.insert v S))
      (Subset.insert p1 (Subset.insert p2 (Subset.insert p3 (Subset.insert p4 S)))) := by
  intro i hi
  simp only [Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hi ⊢
  rcases hi with rfl | rfl | hS
  · rcases hu with rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
  · rcases hv with rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
  · right; right; right; right; exact hS

/-- If a `(k - 2)`-subset `S` sees all 3 labels on `k`-subsets containing `S`,
then some 3 vertices realizing all 3 labels have union of size `≤ k + 2`. -/
theorem union_le_k_add_two_of_full_star {n k : Nat} (hk : 3 ≤ k)
    (ell : KVertex n k -> Fin 3) (S : Subset n) (hS : Subset.card S = k - 2)
    (hall : ∀ j : Fin 3, ∃ X : KVertex n k, Subset.Sub S X.1 ∧ ell X = j) :
    ∃ xs : Fin 3 -> KVertex n k,
      (∀ j : Fin 3, ell (xs j) = j) ∧
      Subset.card (unionFin (fun j => (xs j).1)) ≤ k + 2 := by
  let mkV (u v : Fin n) (hu : S u = false) (hv : S v = false) (huv : u ≠ v) : KVertex n k :=
    ⟨Subset.insert u (Subset.insert v S), by
      have hu2 : Subset.insert v S u = false := by simp [Subset.insert, huv, hu]
      rw [Subset.card_insert_of_not_mem hu2, Subset.card_insert_of_not_mem hv, hS]
      omega⟩
  have extract_pair : ∀ X : KVertex n k, Subset.Sub S X.1 ->
      ∃ u v : Fin n, ∃ (hu : S u = false) (hv : S v = false) (huv : u ≠ v),
        X = mkV u v hu hv huv := by
    intro X hSX
    have hsd_card : Subset.card (Subset.sdiff X.1 S) = 2 := by
      have h1 := Subset.card_sdiff_add_card_inter X.1 S
      have hinter : Subset.inter X.1 S = S := by
        apply Subset.ext; intro i; simp only [Subset.inter]
        cases hSi : S i
        · simp
        · simp [hSX i hSi]
      rw [hinter, X.2, hS] at h1
      omega
    obtain ⟨u, hu_sd⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (Subset.sdiff X.1 S))
    simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hu_sd
    have herase_card : Subset.card (Subset.erase u (Subset.sdiff X.1 S)) = 1 := by
      have h := Subset.card_erase_of_mem (x := u) (s := Subset.sdiff X.1 S)
        (by simp [Subset.sdiff, hu_sd.1, hu_sd.2])
      omega
    obtain ⟨v, hv_er⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (Subset.erase u (Subset.sdiff X.1 S)))
    simp only [Subset.erase, Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hv_er
    have huv : u ≠ v := Ne.symm hv_er.1
    refine ⟨u, v, hu_sd.2, hv_er.2.2, huv, ?_⟩
    have hsub_mk : Subset.Sub (Subset.insert u (Subset.insert v S)) X.1 := by
      intro i hi
      simp only [Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hi
      cases hi with
      | inl h => subst h; exact hu_sd.1
      | inr h =>
        cases h with
        | inl h' => subst h'; exact hv_er.2.1
        | inr h' => exact hSX i h'
    have heq_sub : Subset.insert u (Subset.insert v S) = X.1 :=
      Subset.eq_of_sub_of_card_le hsub_mk (by rw [X.2, (mkV u v hu_sd.2 hv_er.2.2 huv).2]; exact Nat.le_refl k)
    exact Subtype.ext heq_sub.symm
  obtain ⟨X0, hSX0, hX0⟩ := hall 0
  obtain ⟨X1, hSX1, hX1⟩ := hall 1
  obtain ⟨u0, v0, hu0, hv0, huv0, rfl⟩ := extract_pair X0 hSX0
  obtain ⟨u1, v1, hu1, hv1, huv1, rfl⟩ := extract_pair X1 hSX1
  have hex_inc : ∃ a b c : Fin n,
      ∃ (ha : S a = false) (hb : S b = false) (hc : S c = false)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        ell (mkV a b ha hb hab) ≠ ell (mkV a c ha hc hac) := by
    by_cases h1 : u0 = u1
    · subst h1
      have hne : v0 ≠ v1 := fun heq => by subst heq; rw [hX0] at hX1; cases hX1
      exact ⟨u0, v0, v1, hu0, hv0, hv1, huv0, huv1, hne, by rw [hX0, hX1]; decide⟩
    · by_cases h2 : u0 = v1
      · subst h2
        have hne : v0 ≠ u1 := fun heq => by
          subst heq
          have heqV : mkV u0 v0 hu0 hv0 huv0 = mkV v0 u0 hv0 hu0 huv1 := by
            apply Subtype.ext; apply Subset.ext; intro i
            simp only [mkV, Subset.insert]; cases decide (i = u0) <;> cases decide (i = v0) <;> cases S i <;> rfl
          rw [heqV, hX1] at hX0; cases hX0
        have heqV : mkV u0 u1 hu0 hu1 (Ne.symm huv1) = mkV u1 u0 hu1 hu0 huv1 := by
          apply Subtype.ext; apply Subset.ext; intro i
          simp only [mkV, Subset.insert]; cases decide (i = u0) <;> cases decide (i = u1) <;> cases S i <;> rfl
        exact ⟨u0, v0, u1, hu0, hv0, hu1, huv0, Ne.symm huv1, hne, by rw [hX0, heqV, hX1]; decide⟩
      · by_cases h3 : v0 = u1
        · subst h3
          have heqV : mkV v0 u0 hv0 hu0 (Ne.symm huv0) = mkV u0 v0 hu0 hv0 huv0 := by
            apply Subtype.ext; apply Subset.ext; intro i
            simp only [mkV, Subset.insert]; cases decide (i = u0) <;> cases decide (i = v0) <;> cases S i <;> rfl
          exact ⟨v0, u0, v1, hv0, hu0, hv1, Ne.symm huv0, huv1, h2, by rw [heqV, hX0, hX1]; decide⟩
        · by_cases h4 : v0 = v1
          · subst h4
            have heqV1 : mkV v0 u0 hv0 hu0 (Ne.symm huv0) = mkV u0 v0 hu0 hv0 huv0 := by
              apply Subtype.ext; apply Subset.ext; intro i
              simp only [mkV, Subset.insert]; cases decide (i = u0) <;> cases decide (i = v0) <;> cases S i <;> rfl
            have heqV2 : mkV v0 u1 hv0 hu1 (Ne.symm huv1) = mkV u1 v0 hu1 hv0 huv1 := by
              apply Subtype.ext; apply Subset.ext; intro i
              simp only [mkV, Subset.insert]; cases decide (i = u1) <;> cases decide (i = v0) <;> cases S i <;> rfl
            exact ⟨v0, u0, u1, hv0, hu0, hu1, Ne.symm huv0, Ne.symm huv1, h1, by rw [heqV1, heqV2, hX0, hX1]; decide⟩
          · let E := mkV u0 u1 hu0 hu1 h1
            by_cases hE0 : ell (mkV u0 v0 hu0 hv0 huv0) = ell E
            · have heqV : mkV u1 u0 hu1 hu0 (Ne.symm h1) = E := by
                apply Subtype.ext; apply Subset.ext; intro i
                simp only [mkV, E, Subset.insert]; cases decide (i = u0) <;> cases decide (i = u1) <;> cases S i <;> rfl
              refine ⟨u1, u0, v1, hu1, hu0, hv1, Ne.symm h1, huv1, h2, ?_⟩
              rw [heqV, ← hE0, hX0, hX1]; decide
            · exact ⟨u0, v0, u1, hu0, hv0, hu1, huv0, h1, h3, hE0⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, habc_ne⟩ := hex_inc
  let Vab := mkV a b ha hb hab
  let Vac := mkV a c ha hc hac
  let l1 := ell Vab
  let l2 := ell Vac
  obtain ⟨l3, hl3_1, hl3_2, hl3_uniq⟩ := fin3_third_of_ne l1 l2 habc_ne
  obtain ⟨X3, hSX3, hX3⟩ := hall l3
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := extract_pair X3 hSX3
  let Vxy := mkV x y hx hy hxy
  have mk_result : ∀ (P Q R : KVertex n k) (p1 p2 p3 p4 : Fin n),
      ell P = l1 -> ell Q = l2 -> ell R = l3 ->
      Subset.Sub P.1 (Subset.insert p1 (Subset.insert p2 (Subset.insert p3 (Subset.insert p4 S)))) ->
      Subset.Sub Q.1 (Subset.insert p1 (Subset.insert p2 (Subset.insert p3 (Subset.insert p4 S)))) ->
      Subset.Sub R.1 (Subset.insert p1 (Subset.insert p2 (Subset.insert p3 (Subset.insert p4 S)))) ->
      ∃ xs : Fin 3 -> KVertex n k,
        (∀ j : Fin 3, ell (xs j) = j) ∧
        Subset.card (unionFin (fun j => (xs j).1)) ≤ k + 2 := by
    intro P Q R p1 p2 p3 p4 hP hQ hR hsP hsQ hsR
    let xs : Fin 3 -> KVertex n k := fun j =>
      if j = l1 then P else if j = l2 then Q else R
    have hxs_ell : ∀ j : Fin 3, ell (xs j) = j := by
      intro j; dsimp only [xs]
      by_cases h1 : j = l1
      · subst h1; simp [hP]
      · by_cases h2 : j = l2
        · subst h2; simp [h1, hQ]
        · have h3 : j = l3 := hl3_uniq j h1 h2
          subst h3; simp [h1, h2, hR]
    let target := Subset.insert p1 (Subset.insert p2 (Subset.insert p3 (Subset.insert p4 S)))
    have hsub : Subset.Sub (unionFin (fun j => (xs j).1)) target := by
      intro i hi
      obtain ⟨j, hj⟩ := (mem_unionFin (fun j => (xs j).1) i).mp hi
      dsimp only [xs] at hj
      split at hj
      · exact hsP i hj
      · split at hj
        · exact hsQ i hj
        · exact hsR i hj
    have hcard_t : Subset.card target ≤ k + 2 := by
      have h1 := Subset.card_insert_le p1 (Subset.insert p2 (Subset.insert p3 (Subset.insert p4 S)))
      have h2 := Subset.card_insert_le p2 (Subset.insert p3 (Subset.insert p4 S))
      have h3 := Subset.card_insert_le p3 (Subset.insert p4 S)
      have h4 := Subset.card_insert_le p4 S
      have h5 : (((Subset.card S + 1) + 1) + 1) + 1 = k + 2 := by
        rw [hS]
        have hk2 : k - 2 + 2 = k := Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hk)
        calc (((k - 2 + 1) + 1) + 1) + 1 = (k - 2 + 2) + 2 := by simp [Nat.add_assoc]
          _ = k + 2 := by rw [hk2]
      calc Subset.card target
          ≤ Subset.card (Subset.insert p2 (Subset.insert p3 (Subset.insert p4 S))) + 1 := h1
        _ ≤ (Subset.card (Subset.insert p3 (Subset.insert p4 S)) + 1) + 1 := Nat.add_le_add_right h2 1
        _ ≤ ((Subset.card (Subset.insert p4 S) + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right h3 1) 1
        _ ≤ (((Subset.card S + 1) + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h4 1) 1) 1
        _ = k + 2 := h5
    exact ⟨xs, hxs_ell, Nat.le_trans (Subset.card_le_of_sub hsub) hcard_t⟩
  by_cases hxa : x = a
  · exact mk_result Vab Vac Vxy a b c y rfl rfl hX3
      (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
      (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
      (sub_insert4 (Or.inl hxa) (Or.inr (Or.inr (Or.inr rfl))))
  · by_cases hxb : x = b
    · exact mk_result Vab Vac Vxy a b c y rfl rfl hX3
        (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
        (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
        (sub_insert4 (Or.inr (Or.inl hxb)) (Or.inr (Or.inr (Or.inr rfl))))
    · by_cases hxc : x = c
      · exact mk_result Vab Vac Vxy a b c y rfl rfl hX3
          (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
          (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
          (sub_insert4 (Or.inr (Or.inr (Or.inl hxc))) (Or.inr (Or.inr (Or.inr rfl))))
      · by_cases hya : y = a
        · exact mk_result Vab Vac Vxy a b c x rfl rfl hX3
            (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
            (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
            (sub_insert4 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl hya))
        · by_cases hyb : y = b
          · exact mk_result Vab Vac Vxy a b c x rfl rfl hX3
              (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
              (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
              (sub_insert4 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl hyb)))
          · by_cases hyc : y = c
            · exact mk_result Vab Vac Vxy a b c x rfl rfl hX3
                (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
                (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
                (sub_insert4 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl hyc))))
            · let Vax := mkV a x ha hx (Ne.symm hxa)
              by_cases hlax1 : ell Vax = l1
              · exact mk_result Vax Vac Vxy a c x y hlax1 rfl hX3
                  (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
                  (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
                  (sub_insert4 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))))
              · by_cases hlax2 : ell Vax = l2
                · exact mk_result Vab Vax Vxy a b x y rfl hlax2 hX3
                    (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
                    (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
                    (sub_insert4 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))))
                · have hlax3 : ell Vax = l3 := hl3_uniq (ell Vax) hlax1 hlax2
                  exact mk_result Vab Vac Vax a b c x rfl rfl hlax3
                    (sub_insert4 (Or.inl rfl) (Or.inr (Or.inl rfl)))
                    (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
                    (sub_insert4 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))

/-- **General-`k`, `q = 3` Exact Missing-Label / Divisibility Transfer Theorem:**
For ALL `k ≥ 3` and ALL `n ≥ 2 * k + 3` such that `(n - 2 * k + 1)` does not divide `k`:
`P(n, k) ≥ 3` implies `F(n, k) ≥ 4`! -/
theorem transfer_q3_exact_general {n k : Nat}
    (hk : 3 ≤ k) (hn : 2 * k + 3 ≤ n) (hndiv : ¬ ((n - 2 * k + 1) ∣ k))
    (hno_part : ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k 2 c) :
    ¬ ∃ c : KVertex n k -> Nat, IsFullCFON n k 3 c := by
  intro ⟨c, hc⟩
  obtain ⟨ell, hell⟩ := exists_witness_label_map hc (by omega)
  have hsurj := label_surjective_of_no_partial hc hell (by simpa using hno_part)
  have hmiss : ∀ S : KVertex n (k - 2), ∃ j : Fin 3, ∀ X : KVertex n k, Subset.Sub S.1 X.1 -> ell X ≠ j := by
    intro S
    let hasLabel (j : Fin 3) : Bool :=
      (allKVertices n k).any (fun X => decide (Subset.Sub S.1 X.1 ∧ ell X = j))
    cases h0 : hasLabel 0
    · refine ⟨0, fun X hSX heq => ?_⟩
      have htrue : hasLabel 0 = true := by
        dsimp only [hasLabel]; rw [List.any_eq_true]
        exact ⟨X, mem_allKVertices X, by simp [hSX, heq]⟩
      rw [h0] at htrue; cases htrue
    · cases h1 : hasLabel 1
      · refine ⟨1, fun X hSX heq => ?_⟩
        have htrue : hasLabel 1 = true := by
          dsimp only [hasLabel]; rw [List.any_eq_true]
          exact ⟨X, mem_allKVertices X, by simp [hSX, heq]⟩
        rw [h1] at htrue; cases htrue
      · cases h2 : hasLabel 2
        · refine ⟨2, fun X hSX heq => ?_⟩
          have htrue : hasLabel 2 = true := by
            dsimp only [hasLabel]; rw [List.any_eq_true]
            exact ⟨X, mem_allKVertices X, by simp [hSX, heq]⟩
          rw [h2] at htrue; cases htrue
        · have hall : ∀ j : Fin 3, ∃ X : KVertex n k, Subset.Sub S.1 X.1 ∧ ell X = j := by
            intro j
            have hj_true : hasLabel j = true := by
              rcases fin3_cases j with rfl | rfl | rfl
              · exact h0
              · exact h1
              · exact h2
            dsimp only [hasLabel] at hj_true
            rw [List.any_eq_true] at hj_true
            obtain ⟨X, _, hX⟩ := hj_true
            simp only [decide_eq_true_eq] at hX
            exact ⟨X, hX.1, hX.2⟩
          obtain ⟨xs, hxs, hcard⟩ := union_le_k_add_two_of_full_star hk ell S.1 S.2 hall
          have hout := outside_k_set_bound hc hell xs hxs
          have hsub : k + 1 ≤ n - Subset.card (unionFin (fun j => (xs j).1)) := by omega
          have hmono := choose_mono_left (k := k) hsub
          rw [choose_succ_self] at hmono
          omega
  let f : KVertex n (k - 2) -> Fin 3 := fun S =>
    if (allKVertices n k).all (fun X => !decide (Subset.Sub S.1 X.1) || decide (ell X ≠ 0)) then 0
    else if (allKVertices n k).all (fun X => !decide (Subset.Sub S.1 X.1) || decide (ell X ≠ 1)) then 1
    else 2
  have hf_miss : ∀ S : KVertex n (k - 2), ∀ X : KVertex n k, Subset.Sub S.1 X.1 -> ell X ≠ f S := by
    intro S X hSX
    dsimp only [f]
    split
    · rename_i h0
      rw [List.all_eq_true] at h0
      have := h0 X (mem_allKVertices X)
      simp [hSX] at this; exact this
    · split
      · rename_i h1
        rw [List.all_eq_true] at h1
        have := h1 X (mem_allKVertices X)
        simp [hSX] at this; exact this
      · rename_i h0 h1
        obtain ⟨j, hj⟩ := hmiss S
        have hj0 : j ≠ 0 := by
          intro heq; subst heq
          apply h0; rw [List.all_eq_true]; intro Y _
          by_cases hSY : Subset.Sub S.1 Y.1
          · simp [hSY, hj Y hSY]
          · simp [hSY]
        have hj1 : j ≠ 1 := by
          intro heq; subst heq
          apply h1; rw [List.all_eq_true]; intro Y _
          by_cases hSY : Subset.Sub S.1 Y.1
          · simp [hSY, hj Y hSY]
          · simp [hSY]
        have hj2 : j = 2 := by
          rcases fin3_cases j with rfl | rfl | rfl
          · exact absurd rfl hj0
          · exact absurd rfl hj1
          · rfl
        subst hj2
        exact hj X hSX
  obtain ⟨S0s, _, hS0card⟩ := Subset.exists_sub_of_card_le (Subset.univ (n := n)) (k - 2) (by rw [Subset.card_univ]; omega)
  let S0 : KVertex n (k - 2) := ⟨S0s, hS0card⟩
  obtain ⟨X_hit, hX_hit⟩ := hsurj (f S0)
  obtain ⟨S1s, hS1sub, hS1card⟩ := Subset.exists_sub_of_card_le X_hit.1 (k - 2) (by rw [X_hit.2]; omega)
  let S1 : KVertex n (k - 2) := ⟨S1s, hS1card⟩
  have hf_ne : f S0 ≠ f S1 := by
    intro heq
    have hneq := hf_miss S1 X_hit hS1sub
    rw [hX_hit, heq] at hneq
    exact hneq rfl
  obtain ⟨Sa, Sb, hfab_ne, hTab_card⟩ := johnson_adjacent_pair f S0 S1 hf_ne
  let T : Subset n := Subset.union Sa.1 Sb.1
  have hT_card : Subset.card T = k - 1 := by
    dsimp only [T]; rw [hTab_card]; omega
  obtain ⟨c3, hc3_a, hc3_b, hc3_uniq⟩ := fin3_third_of_ne (f Sa) (f Sb) hfab_ne
  have hstar : ∀ (x : Fin n) (hx : T x = false),
      HasUniqueWitness c 3 ⟨Subset.insert x T, by rw [Subset.card_insert_of_not_mem hx, hT_card]; omega⟩ (c3.val + 1) := by
    intro x hx
    let Xx : KVertex n k := ⟨Subset.insert x T, by rw [Subset.card_insert_of_not_mem hx, hT_card]; omega⟩
    have hSa : Subset.Sub Sa.1 Xx.1 := fun i hi => by simp [Xx, Subset.insert, T, Subset.union, hi]
    have hSb : Subset.Sub Sb.1 Xx.1 := fun i hi => by simp [Xx, Subset.insert, T, Subset.union, hi]
    have hna := hf_miss Sa Xx hSa
    have hnb := hf_miss Sb Xx hSb
    have hlc3 : ell Xx = c3 := hc3_uniq (ell Xx) hna hnb
    have hw := hell Xx
    rw [hlc3] at hw
    exact hw
  exact hndiv (divisibility_of_monochromatic_star (by omega) (by omega) T hT_card hstar)

/-- Corollary for ALL `k ≥ 3` and ALL `n ≥ 3 * k`: `P(n, k) ≥ 3 -> F(n, k) ≥ 4`. -/
theorem transfer_q3_general_3k {n k : Nat} (hk : 3 ≤ k) (hn : 3 * k ≤ n)
    (hno_part : ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k 2 c) :
    ¬ ∃ c : KVertex n k -> Nat, IsFullCFON n k 3 c := by
  refine transfer_q3_exact_general hk (by omega) ?_ hno_part
  intro ⟨m, hm⟩
  cases m with
  | zero => simp at hm; omega
  | succ m' =>
    have h1 : k < n - 2 * k + 1 := by omega
    have h2 : n - 2 * k + 1 ≤ (n - 2 * k + 1) * (m' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Corollary for `k = 3`: for ALL `n ≥ 9`, `P(n, 3) ≥ 3 -> F(n, 3) ≥ 4`. -/
theorem transfer_k3_q3_n9 {n : Nat} (hn : 9 ≤ n)
    (hno_part : ¬ ∃ c : KVertex n 3 -> Nat, IsPartialCFON n 3 2 c) :
    ¬ ∃ c : KVertex n 3 -> Nat, IsFullCFON n 3 3 c :=
  transfer_q3_general_3k (k := 3) (by omega) (by omega) hno_part

/-- Corollary for `k = 4`: for ALL `n ≥ 12`, `P(n, 4) ≥ 3 -> F(n, 4) ≥ 4`. -/
theorem transfer_k4_q3_n12 {n : Nat} (hn : 12 ≤ n)
    (hno_part : ¬ ∃ c : KVertex n 4 -> Nat, IsPartialCFON n 4 2 c) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsFullCFON n 4 3 c :=
  transfer_q3_general_3k (k := 4) (by omega) (by omega) hno_part

end KneserCFON
