/-
KneserCFON/TraceCounting.lean
Pure Init-only Lean 4 formalization of:
1. Trace Reformulation and Trace Union Bound (`|tau(T1) U tau(T2)| >= m - k + 1`).
2. Exact Trace Threshold Theorem (equivalent by complementation to Kreher & Rees 2001 /
   Tits 1964 for nontrivial Steiner k-wise balanced designs): for ALL `k >= 2` and ALL
   `m >= 2 * k + 1`, no trace family of size >= 2 covers every `(m - k)`-subset uniquely
   (self-contained 10-line Pigeonhole Principle proof, zero binomial calculations).
3. Adjacent-`s`-Set Trace Union Lemma (`|tau(T1) U tau(T2)| <= max k (s + 1)`).
4. Singleton-Hitting / Padding Lemma: for ALL `k >= 1, 1 <= q <= k, n >= (2*q - 1)*k`,
   every color class in a partial `q`-coloring has size >= 2.
5. General-`k`, `q = 2` Analytical Threshold: `P(n, k) >= 3` for ALL `k >= 2, n >= 4 * k`
   (corollaries: `P(n, 3) >= 3` for `n >= 12`, `P(n, 4) >= 3` and `F(n, 4) >= 4` for `n >= 16`).
6. General-`k` Improved Partial & Full Thresholds:
   - `n >= 2 * q * k + 1` -> `P(n, k) >= q + 1` (hence `P(n, k) = k + 1, F(n, k) = k + 2` for `n >= 2k^2 + 1`).
   - Swap-Loss Inequality + Padding-Barrier Threshold:
     * For ALL `k >= 5` and ALL `n >= 2 * k^2 - k`: `P(n, k) = k + 1` and `F(n, k) = k + 2`.
     * For `k = 4` and ALL `n >= 28`: `P(n, 4) = 5` and `F(n, 4) = 6`.
     * For `k = 4` and ALL `n >= 22`: `P(n, 4) >= 4` and `F(n, 4) >= 5`.
Zero Mathlib, zero external dependencies, zero sorry, zero native_decide.
-/

import KneserCFON.LabelTransfer

namespace KneserCFON

/-! ## Section 0: Reusable Set & List Helpers -/

theorem card_sdiff_of_sub {n : Nat} {s t : Subset n} (h : Subset.Sub t s) :
    Subset.card (Subset.sdiff s t) = Subset.card s - Subset.card t := by
  have h1 := Subset.card_sdiff_add_card_inter s t
  have hinter : Subset.inter s t = t := by
    apply Subset.ext; intro i; simp only [Subset.inter]
    cases hi : t i
    · simp
    · simp [h i hi]
  rw [hinter] at h1
  omega

theorem card_compl_eq {n : Nat} (s : Subset n) :
    Subset.card (Subset.compl s) = n - Subset.card s := by
  have h := Subset.card_compl_add s
  omega

theorem disj_of_sub_disj {n : Nat} {X A U : Subset n}
    (hXU : Subset.Disj X U) (hAU : Subset.Sub A U) : Subset.Disj X A := by
  intro i hiX
  cases hAi : A i
  · rfl
  · have hUi := hAU i hAi
    have hUf := hXU i hiX
    rw [hUi] at hUf; cases hUf

theorem fubini_countP {α β : Type} (l1 : List α) (l2 : List β) (p : α -> β -> Bool) :
    (l1.map (fun a => l2.countP (fun b => p a b))).sum =
    (l2.map (fun b => l1.countP (fun a => p a b))).sum := by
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
      cases p a b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

theorem list_map_sum_le {α : Type} (l : List α) (f g : α -> Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem list_extract_two {α : Type} {l : List α} (hnd : l.Nodup) (hle : 2 ≤ l.length) :
    ∃ a b : α, a ∈ l ∧ b ∈ l ∧ a ≠ b := by
  cases l with
  | nil => simp at hle
  | cons a rest =>
    cases rest with
    | nil => simp at hle
    | cons b _ =>
      have ⟨hnot, _⟩ := List.nodup_cons.mp hnd
      exact ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self,
        fun heq => hnot (heq ▸ List.mem_cons_self)⟩

theorem list_extract_other {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (hle : 2 ≤ l.length) (x : α) : ∃ y ∈ l, x ≠ y := by
  obtain ⟨a, b, ha, hb, hab⟩ := list_extract_two hnd hle
  by_cases hxa : x = a
  · subst hxa; exact ⟨b, hb, hab⟩
  · exact ⟨a, ha, hxa⟩

theorem mul_two_pred (k q : Nat) (hq : 1 ≤ q) :
    2 * k * (q - 1) + 2 * k = 2 * q * k := by
  have h1 : 2 * k * (q - 1) = (2 * (q - 1)) * k := by
    calc 2 * k * (q - 1) = 2 * (k * (q - 1)) := Nat.mul_assoc _ _ _
      _ = 2 * ((q - 1) * k) := by rw [Nat.mul_comm k (q - 1)]
      _ = (2 * (q - 1)) * k := (Nat.mul_assoc _ _ _).symm
  rw [h1, ← Nat.add_mul]
  have : 2 * (q - 1) + 2 = 2 * q := by omega
  rw [this]

theorem mul_two_pred_add_k (k q : Nat) (hq : 1 ≤ q) :
    2 * k * (q - 1) + k = (2 * q - 1) * k := by
  have h1 : 2 * k * (q - 1) = (2 * (q - 1)) * k := by
    calc 2 * k * (q - 1) = 2 * (k * (q - 1)) := Nat.mul_assoc _ _ _
      _ = 2 * ((q - 1) * k) := by rw [Nat.mul_comm k (q - 1)]
      _ = (2 * (q - 1)) * k := (Nat.mul_assoc _ _ _).symm
  have h2 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  calc 2 * k * (q - 1) + k = (2 * (q - 1)) * k + 1 * k := by rw [h1, Nat.one_mul]
    _ = (2 * (q - 1) + 1) * k := (Nat.add_mul _ _ _).symm
    _ = (2 * q - 1) * k := by rw [h2]

/-! ## Section 1: Trace Reformulation and Trace Union Bound -/

/-- The trace of a `k`-subset `T` on the residual ground set `M` is `T ∩ M`. -/
def traceOn {n : Nat} (M : Subset n) (T : Subset n) : Subset n :=
  Subset.inter T M

theorem traceOn_sub_M {n : Nat} (M T : Subset n) :
    Subset.Sub (traceOn M T) M :=
  fun _ hi => by simp only [traceOn, Subset.inter, Bool.and_eq_true] at hi; exact hi.2

theorem traceOn_card_le {n : Nat} (M T : Subset n) :
    Subset.card (traceOn M T) ≤ Subset.card T :=
  Subset.card_le_of_sub (fun _ hi => by simp only [traceOn, Subset.inter, Bool.and_eq_true] at hi; exact hi.1)

theorem disj_iff_traceOn_sub_sdiff {n : Nat} (M T X : Subset n) (hXM : Subset.Sub X M) :
    Subset.Disj X T ↔ Subset.Sub (traceOn M T) (Subset.sdiff M X) := by
  constructor
  · intro hdisj i hi
    simp only [traceOn, Subset.inter, Bool.and_eq_true] at hi
    simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true', hi.2, true_and]
    exact Subset.disj_symm hdisj i hi.1
  · intro hsub i hiX
    cases hiT : T i
    · rfl
    · have hiM : M i = true := hXM i hiX
      have htr : traceOn M T i = true := by simp [traceOn, Subset.inter, hiT, hiM]
      have hsd := hsub i htr
      simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hsd
      rw [hiX] at hsd; cases hsd.2

/-- Abstract exact-cover trace system on a residual ground set `M` of size `m`. -/
structure ExactTraceSystem (n k : Nat) (M : Subset n) (C : List (KVertex n k)) : Prop where
  nodup : C.Nodup
  cover : ∀ Y : Subset n, Subset.Sub Y M -> Subset.card Y = Subset.card M - k ->
    ∃ T ∈ C, Subset.Sub (traceOn M T.1) Y ∧
      ∀ T' ∈ C, Subset.Sub (traceOn M T'.1) Y -> T' = T

/-- Derive an `ExactTraceSystem` from protecting `q - 1` color classes with union `U`. -/
theorem exactTraceSystem_of_protected {n k q : Nat} {c : KVertex n k -> Nat}
    (hc : IsPartialCFON n k q c)
    (col0 : Nat) (U : Subset n) (hkM : k ≤ Subset.card (Subset.compl U))
    (hprot : ∀ col : Nat, 1 ≤ col -> col ≤ q -> col ≠ col0 ->
      ∃ A B : KVertex n k, A ≠ B ∧ c A = col ∧ c B = col ∧
        Subset.Sub A.1 U ∧ Subset.Sub B.1 U) :
    ExactTraceSystem n k (Subset.compl U)
      ((allKVertices n k).filter (fun T => decide (c T = col0))) := by
  refine ⟨(nodup_allKVertices n k).filter _, ?_⟩
  intro Y hYM hYcard
  have hXsub : Subset.Sub (Subset.sdiff (Subset.compl U) Y) (Subset.compl U) := fun i hi => by
    simp only [Subset.sdiff, Bool.and_eq_true] at hi; exact hi.1
  have hXcard : Subset.card (Subset.sdiff (Subset.compl U) Y) = k := by
    rw [card_sdiff_of_sub hYM, hYcard]; omega
  let X : KVertex n k := ⟨Subset.sdiff (Subset.compl U) Y, hXcard⟩
  have hXdisjU : Subset.Disj X.1 U := Subset.disj_iff_sub_compl.mpr hXsub
  obtain ⟨col, hcol1, hcolq, T0, hXT0, hcT0, huniq⟩ := hc.2 X
  have hcol_eq : col = col0 := by
    by_cases hne : col = col0
    · exact hne
    · obtain ⟨A, B, hAB, hcA, hcB, hAU, hBU⟩ := hprot col hcol1 hcolq hne
      have hXA : KAdj X A := disj_of_sub_disj hXdisjU hAU
      have hXB : KAdj X B := disj_of_sub_disj hXdisjU hBU
      exact absurd ((huniq A hXA hcA).trans (huniq B hXB hcB).symm) hAB
  subst hcol_eq
  have hM_sdiff_X : Subset.sdiff (Subset.compl U) X.1 = Y := by
    apply Subset.ext; intro i
    simp only [X, Subset.sdiff]
    cases hMi : Subset.compl U i
    · cases hYi : Y i
      · rfl
      · have h1 := hYM i hYi; rw [hMi] at h1; cases h1
    · cases hYi : Y i <;> rfl
  have hT0_C : T0 ∈ (allKVertices n k).filter (fun T => decide (c T = col)) :=
    List.mem_filter.mpr ⟨mem_allKVertices T0, by simp [hcT0]⟩
  have hT0_sub : Subset.Sub (traceOn (Subset.compl U) T0.1) Y := by
    rw [← hM_sdiff_X]
    exact (disj_iff_traceOn_sub_sdiff (Subset.compl U) T0.1 X.1 hXsub).mp hXT0
  refine ⟨T0, hT0_C, hT0_sub, ?_⟩
  intro T' hT'C hT'sub
  have hcT' : c T' = col := by
    have := (List.mem_filter.mp hT'C).2; simp at this; exact this
  have hXT' : KAdj X T' := by
    rw [← hM_sdiff_X] at hT'sub
    exact (disj_iff_traceOn_sub_sdiff (Subset.compl U) T'.1 X.1 hXsub).mpr hT'sub
  exact huniq T' hXT' hcT'

/-- **Trace Union Bound:** Distinct indexed traces `T1 ≠ T2` in an `ExactTraceSystem`
satisfy `|tau(T1) ∪ tau(T2)| ≥ m - k + 1`. -/
theorem trace_union_bound {n k : Nat} {M : Subset n} {C : List (KVertex n k)}
    (hsys : ExactTraceSystem n k M C) (hkM : k ≤ Subset.card M)
    {T1 T2 : KVertex n k} (h1 : T1 ∈ C) (h2 : T2 ∈ C) (hne : T1 ≠ T2) :
    Subset.card M - k + 1 ≤ Subset.card (Subset.union (traceOn M T1.1) (traceOn M T2.1)) := by
  let U12 := Subset.union (traceOn M T1.1) (traceOn M T2.1)
  have hU12_sub : Subset.Sub U12 M := by
    intro i hi
    simp only [U12, Subset.union, Bool.or_eq_true] at hi
    cases hi with
    | inl h => exact traceOn_sub_M M T1.1 i h
    | inr h => exact traceOn_sub_M M T2.1 i h
  by_cases hle : Subset.card U12 ≤ Subset.card M - k
  · have hsd_card : Subset.card M - k - Subset.card U12 ≤ Subset.card (Subset.sdiff M U12) := by
      rw [card_sdiff_of_sub hU12_sub]; omega
    obtain ⟨D, hDsub, hDcard⟩ := Subset.exists_sub_of_card_le (Subset.sdiff M U12)
      (Subset.card M - k - Subset.card U12) hsd_card
    have hdisj : Subset.Disj U12 D := by
      intro i hiU
      cases hiD : D i
      · rfl
      · have := hDsub i hiD
        simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at this
        rw [hiU] at this; cases this.2
    let Y := Subset.union U12 D
    have hYM : Subset.Sub Y M := by
      intro i hi
      simp only [Y, Subset.union, Bool.or_eq_true] at hi
      cases hi with
      | inl h => exact hU12_sub i h
      | inr h =>
        have := hDsub i h
        simp only [Subset.sdiff, Bool.and_eq_true] at this
        exact this.1
    have hYcard : Subset.card Y = Subset.card M - k := by
      change Subset.card (Subset.union U12 D) = Subset.card M - k
      rw [Subset.card_union_of_disj hdisj, hDcard]; omega
    obtain ⟨T0, _, _, huniq⟩ := hsys.cover Y hYM hYcard
    have hT1_Y : Subset.Sub (traceOn M T1.1) Y := fun i hi => by simp [Y, U12, Subset.union, hi]
    have hT2_Y : Subset.Sub (traceOn M T2.1) Y := fun i hi => by simp [Y, U12, Subset.union, hi]
    exact absurd ((huniq T1 h1 hT1_Y).trans (huniq T2 h2 hT2_Y).symm) hne
  · change Subset.card M - k + 1 ≤ Subset.card U12; omega

/-! ## Section 2: Exact Trace Threshold Theorem (`m ≥ 2 * k + 1` ALWAYS Impossible!) -/

/-- **Exact Trace Threshold Theorem (cf. Kreher & Rees 2001; Tits 1964):**
For ALL `k ≥ 2` and ALL `m ≥ 2 * k + 1`, no `ExactTraceSystem` on an `m`-set `M`
can have `|C| ≥ 2`. Equivalent by complementation to the block-size bound for nontrivial
Steiner `k`-wise balanced designs; proved here via a 10-line Pigeonhole Principle argument. -/
theorem trace_impossible_ge_2k_add_1 {n k : Nat} {M : Subset n} {C : List (KVertex n k)}
    (hk : 2 ≤ k) (hm : 2 * k + 1 ≤ Subset.card M) (hC2 : 2 ≤ C.length) :
    ¬ ExactTraceSystem n k M C := by
  intro hsys
  obtain ⟨A, B0, hA_C, hB0_C, hAB0_ne⟩ := list_extract_two hsys.nodup hC2
  have htA_sub : Subset.Sub (traceOn M A.1) M := traceOn_sub_M M A.1
  have htA_le : Subset.card (traceOn M A.1) ≤ k := by
    have := traceOn_card_le M A.1; rw [A.2] at this; exact this
  have htB0_le : Subset.card (traceOn M B0.1) ≤ k := by
    have := traceOn_card_le M B0.1; rw [B0.2] at this; exact this
  have hub0 := trace_union_bound hsys (by omega) hA_C hB0_C hAB0_ne
  have hule0 := Subset.card_union_le (traceOn M A.1) (traceOn M B0.1)
  have hr_ge : 2 ≤ Subset.card (traceOn M A.1) := by omega
  -- Pick a ∈ traceOn M A
  obtain ⟨a, ha_tA⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (traceOn M A.1))
  have hM'_card : Subset.card (Subset.sdiff M (traceOn M A.1)) =
      Subset.card M - Subset.card (traceOn M A.1) := card_sdiff_of_sub htA_sub
  have hd_sub_le : Subset.card M - k - Subset.card (traceOn M A.1) ≤
      Subset.card (Subset.sdiff M (traceOn M A.1)) := by omega
  obtain ⟨E, hEM', hEcard⟩ := Subset.exists_sub_of_card_le (Subset.sdiff M (traceOn M A.1))
    (Subset.card M - k - Subset.card (traceOn M A.1)) hd_sub_le
  have hXset_card : Subset.card (Subset.sdiff (Subset.sdiff M (traceOn M A.1)) E) = k := by
    rw [card_sdiff_of_sub hEM', hM'_card, hEcard]; omega
  have hA_erase_card : Subset.card (Subset.erase a (traceOn M A.1)) =
      Subset.card (traceOn M A.1) - 1 := by
    have := Subset.card_erase_of_mem ha_tA; omega
  have hdisj_AE : Subset.Disj (Subset.erase a (traceOn M A.1)) E := by
    intro i hiA
    cases hiE : E i
    · rfl
    · have hM'i := hEM' i hiE
      simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hM'i
      simp only [Subset.erase, Bool.and_eq_true] at hiA
      rw [hiA.2] at hM'i; cases hM'i.2
  let Xlist : List (Fin n) := (List.finRange n).filter (Subset.sdiff (Subset.sdiff M (traceOn M A.1)) E)
  let Alist : List (Fin n) := (List.finRange n).filter (Subset.erase a (traceOn M A.1))
  have hXlist_len : Xlist.length = k := by
    dsimp only [Xlist]; rw [Subset.length_filter_eq_countP]; exact hXset_card
  have hAlist_len : Alist.length = Subset.card (traceOn M A.1) - 1 := by
    dsimp only [Alist]; rw [Subset.length_filter_eq_countP]; exact hA_erase_card
  let Sx (x : Fin n) : Subset n := Subset.insert x (Subset.union (Subset.erase a (traceOn M A.1)) E)
  have hSx_props : ∀ x : Fin n, Subset.sdiff (Subset.sdiff M (traceOn M A.1)) E x = true ->
      Subset.Sub (Sx x) M ∧ Subset.card (Sx x) = Subset.card M - k := by
    intro x hxX
    simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hxX
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [Sx, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
        decide_eq_true_eq, Bool.and_eq_true] at hi
      rcases hi with rfl | (h1 | h2)
      · exact hxX.1.1
      · exact htA_sub i h1.2
      · have := hEM' i h2; simp only [Subset.sdiff, Bool.and_eq_true] at this; exact this.1
    · have hx_not : Subset.union (Subset.erase a (traceOn M A.1)) E x = false := by
        simp [Subset.union, Subset.erase, hxX.1.2, hxX.2]
      dsimp only [Sx]
      rw [Subset.card_insert_of_not_mem hx_not, Subset.card_union_of_disj hdisj_AE, hA_erase_card, hEcard]
      omega
  have hSx_spec : ∀ x : Fin n, Subset.sdiff (Subset.sdiff M (traceOn M A.1)) E x = true ->
      ∃ B ∈ C, Subset.Sub (traceOn M B.1) (Sx x) ∧
        Subset.sdiff (traceOn M B.1) (traceOn M A.1) = Subset.insert x E ∧
        ∃ miss : Fin n, Subset.erase a (traceOn M A.1) miss = true ∧ traceOn M B.1 miss = false := by
    intro x hxX
    have ⟨hSx_subM, hSx_card⟩ := hSx_props x hxX
    simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hxX
    obtain ⟨B, hBC, hBsub, _⟩ := hsys.cover (Sx x) hSx_subM hSx_card
    have hBa_false : traceOn M B.1 a = false := by
      cases hBa : traceOn M B.1 a
      · rfl
      · have hSa := hBsub a hBa
        simp only [Sx, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
          decide_eq_true_eq, Bool.and_eq_true, decide_true, Bool.not_true] at hSa
        rcases hSa with hax | (⟨hfl, _⟩ | haE)
        · rw [hax] at ha_tA; rw [hxX.1.2] at ha_tA; cases ha_tA
        · cases hfl
        · have := hEM' a haE
          simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at this
          rw [ha_tA] at this; cases this.2
    have hBA_ne : A ≠ B := fun heq => by subst heq; rw [ha_tA] at hBa_false; cases hBa_false
    have hub := trace_union_bound hsys (by omega) hA_C hBC hBA_ne
    have hsd_ge : Subset.card M - k - Subset.card (traceOn M A.1) + 1 ≤
        Subset.card (Subset.sdiff (traceOn M B.1) (traceOn M A.1)) := by
      have h1 := Subset.card_union_eq_card_add_sdiff (traceOn M A.1) (traceOn M B.1)
      omega
    have hsd_sub : Subset.Sub (Subset.sdiff (traceOn M B.1) (traceOn M A.1)) (Subset.insert x E) := by
      intro i hi
      simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hi
      have hiS := hBsub i hi.1
      simp only [Sx, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
        decide_eq_true_eq, Bool.and_eq_true] at hiS
      simp only [Subset.insert, Bool.or_eq_true, decide_eq_true_eq]
      rcases hiS with hix | (⟨_, hitA⟩ | hiE)
      · exact Or.inl hix
      · rw [hi.2] at hitA; cases hitA
      · exact Or.inr hiE
    have hins_card : Subset.card (Subset.insert x E) =
        Subset.card M - k - Subset.card (traceOn M A.1) + 1 := by
      rw [Subset.card_insert_of_not_mem hxX.2, hEcard]
    have hsd_eq : Subset.sdiff (traceOn M B.1) (traceOn M A.1) = Subset.insert x E :=
      Subset.eq_of_sub_of_card_le hsd_sub (by rw [hins_card]; exact hsd_ge)
    have hinter_le : Subset.card (Subset.inter (traceOn M B.1) (traceOn M A.1)) ≤
        Subset.card (traceOn M A.1) - 2 := by
      have h1 := Subset.card_sdiff_add_card_inter (traceOn M B.1) (traceOn M A.1)
      have h2 : Subset.card (traceOn M B.1) ≤ k := by
        have := traceOn_card_le M B.1; rw [B.2] at this; exact this
      rw [hsd_eq, hins_card] at h1
      omega
    have hinter_sub : Subset.Sub (Subset.inter (traceOn M B.1) (traceOn M A.1))
        (Subset.erase a (traceOn M A.1)) := by
      intro i hi
      simp only [Subset.inter, Bool.and_eq_true] at hi
      have hne_a : i ≠ a := fun heq => by subst heq; rw [hi.1] at hBa_false; cases hBa_false
      simp [Subset.erase, hne_a, hi.2]
    obtain ⟨miss, hmiss_er, hmiss_not⟩ :=
      Subset.exists_mem_sdiff_of_card_lt hinter_sub (by omega)
    have hmiss_notB : traceOn M B.1 miss = false := by
      cases hBm : traceOn M B.1 miss
      · rfl
      · have hmtA : traceOn M A.1 miss = true := by
          simp only [Subset.erase, Bool.and_eq_true] at hmiss_er; exact hmiss_er.2
        have h1 : Subset.inter (traceOn M B.1) (traceOn M A.1) miss = true := by simp [Subset.inter, hBm, hmtA]
        rw [h1] at hmiss_not; cases hmiss_not
    exact ⟨B, hBC, hBsub, hsd_eq, miss, hmiss_er, hmiss_notB⟩
  -- Constructively define pickMiss : Fin n -> Fin n
  let pickB (x : Fin n) : Option (KVertex n k) :=
    C.find? (fun B => decide (Subset.Sub (traceOn M B.1) (Sx x)))
  let pickMiss (x : Fin n) : Fin n :=
    match pickB x with
    | some B =>
      match Alist.find? (fun y => !traceOn M B.1 y) with
      | some y => y
      | none => a
    | none => a
  have hpick_spec : ∀ x ∈ Xlist,
      ∃ B ∈ C,
        Subset.Sub (traceOn M B.1) (Sx x) ∧
        Subset.sdiff (traceOn M B.1) (traceOn M A.1) = Subset.insert x E ∧
        pickMiss x ∈ Alist ∧ traceOn M B.1 (pickMiss x) = false := by
    intro x hx
    have hxX : Subset.sdiff (Subset.sdiff M (traceOn M A.1)) E x = true := (List.mem_filter.mp hx).2
    obtain ⟨B0, hB0C, hB0sub, hB0sd, miss0, hmiss0_er, hmiss0_notB⟩ := hSx_spec x hxX
    cases hfb : pickB x with
    | none =>
      have hnone := List.find?_eq_none.mp hfb B0 hB0C
      simp [hB0sub] at hnone
    | some B =>
      have hBC : B ∈ C := List.mem_of_find?_eq_some hfb
      have hBsub : Subset.Sub (traceOn M B.1) (Sx x) := by
        have := List.find?_some hfb; simp only [decide_eq_true_eq] at this; exact this
      have ⟨hSx_subM, hSx_card⟩ := hSx_props x hxX
      obtain ⟨_, _, _, huniq⟩ := hsys.cover (Sx x) hSx_subM hSx_card
      have hBB0 : B = B0 := (huniq B hBC hBsub).trans (huniq B0 hB0C hB0sub).symm
      subst hBB0
      have hmiss0_in : miss0 ∈ Alist :=
        List.mem_filter.mpr ⟨List.mem_finRange miss0, hmiss0_er⟩
      cases hfm : Alist.find? (fun y => !traceOn M B.1 y) with
      | none =>
        have hnone := List.find?_eq_none.mp hfm miss0 hmiss0_in
        simp [hmiss0_notB] at hnone
      | some y =>
        have hy_in : y ∈ Alist := List.mem_of_find?_eq_some hfm
        have hy_notB : traceOn M B.1 y = false := by
          have := List.find?_some hfm; simp only [Bool.not_eq_true'] at this; exact this
        have hpm : pickMiss x = y := by simp [pickMiss, hfb, hfm]
        rw [hpm]
        exact ⟨B, hBC, hBsub, hB0sd, hy_in, hy_notB⟩
  -- Apply Pigeonhole Principle: |Alist| = r - 1 < k = |Xlist|!
  have hX_nd : Xlist.Nodup := (List.nodup_finRange n).filter _
  have hmaps : ∀ x ∈ Xlist, pickMiss x ∈ Alist := fun x hx => by
    obtain ⟨_, _, _, _, hm, _⟩ := hpick_spec x hx; exact hm
  have hlt : Alist.length < Xlist.length := by rw [hXlist_len, hAlist_len]; omega
  obtain ⟨xi, hxi, xj, hxj, hxij_ne, hmiss_eq⟩ :=
    Subset.pigeonhole_list Xlist Alist pickMiss hX_nd hmaps hlt
  obtain ⟨Bi, hBiC, hBisub, hBisd, hmi_in, hmi_notBi⟩ := hpick_spec xi hxi
  obtain ⟨Bj, hBjC, hBjsub, hBjsd, _, hmj_notBj⟩ := hpick_spec xj hxj
  have hxiX : Subset.sdiff (Subset.sdiff M (traceOn M A.1)) E xi = true := (List.mem_filter.mp hxi).2
  have hxjX : Subset.sdiff (Subset.sdiff M (traceOn M A.1)) E xj = true := (List.mem_filter.mp hxj).2
  simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hxiX hxjX
  have hBiBj_ne : Bi ≠ Bj := by
    intro heq; subst heq
    have hsd_eq : Subset.insert xi E = Subset.insert xj E := hBisd.symm.trans hBjsd
    have hval := congrArg (fun f => f xj) hsd_eq
    simp [Subset.insert, Ne.symm hxij_ne, hxjX.2] at hval
  have hmi_notBj : traceOn M Bj.1 (pickMiss xi) = false := by rw [hmiss_eq]; exact hmj_notBj
  have hmi_er : Subset.erase a (traceOn M A.1) (pickMiss xi) = true := (List.mem_filter.mp hmi_in).2
  -- Construct Y = (erase (pickMiss xi) (erase a tA)) ∪ E ∪ {xi, xj} of size EXACTLY m - k!
  let A2 := Subset.erase (pickMiss xi) (Subset.erase a (traceOn M A.1))
  let Y := Subset.insert xi (Subset.insert xj (Subset.union A2 E))
  have hY_subM : Subset.Sub Y M := by
    intro i hi
    simp only [Y, A2, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true] at hi
    rcases hi with rfl | rfl | (⟨_, _, hitA⟩ | hiE)
    · exact hxiX.1.1
    · exact hxjX.1.1
    · exact htA_sub i hitA
    · have := hEM' i hiE; simp only [Subset.sdiff, Bool.and_eq_true] at this; exact this.1
  have hY_card : Subset.card Y = Subset.card M - k := by
    have hA2_card : Subset.card A2 = Subset.card (traceOn M A.1) - 2 := by
      have := Subset.card_erase_of_mem hmi_er; change Subset.card A2 + 1 = _ at this; omega
    have hdisj_A2E : Subset.Disj A2 E := by
      intro i hiA
      cases hiE : E i
      · rfl
      · have := hEM' i hiE
        simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at this
        simp only [A2, Subset.erase, Bool.and_eq_true] at hiA
        rw [hiA.2.2] at this; cases this.2
    have hxj_not : Subset.union A2 E xj = false := by
      simp [Subset.union, A2, Subset.erase, hxjX.1.2, hxjX.2]
    have hxi_not : Subset.insert xj (Subset.union A2 E) xi = false := by
      simp [Subset.insert, Subset.union, A2, Subset.erase, hxij_ne, hxiX.1.2, hxiX.2]
    change Subset.card (Subset.insert xi (Subset.insert xj (Subset.union A2 E))) = Subset.card M - k
    rw [Subset.card_insert_of_not_mem hxi_not, Subset.card_insert_of_not_mem hxj_not,
      Subset.card_union_of_disj hdisj_A2E, hA2_card, hEcard]
    omega
  have hBi_Y : Subset.Sub (traceOn M Bi.1) Y := by
    intro i hi
    cases hitA : traceOn M A.1 i
    · have hisd : Subset.sdiff (traceOn M Bi.1) (traceOn M A.1) i = true := by simp [Subset.sdiff, hi, hitA]
      rw [hBisd] at hisd
      simp only [Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hisd
      simp only [Y, Subset.insert, Subset.union, Bool.or_eq_true, decide_eq_true_eq]
      cases hisd with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (Or.inr (Or.inr h2))
    · have hiS := hBisub i hi
      simp only [Sx, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
        decide_eq_true_eq, Bool.and_eq_true] at hiS
      have hne_m : i ≠ pickMiss xi := fun heq => by subst heq; rw [hi] at hmi_notBi; cases hmi_notBi
      rcases hiS with rfl | (⟨hnea, _⟩ | hiE)
      · rw [hitA] at hxiX; cases hxiX.1.2
      · simp only [Y, A2, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
          decide_eq_true_eq, Bool.and_eq_true]
        exact Or.inr (Or.inr (Or.inl ⟨by simp [hne_m], hnea, hitA⟩))
      · have := hEM' i hiE; simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at this
        rw [hitA] at this; cases this.2
  have hBj_Y : Subset.Sub (traceOn M Bj.1) Y := by
    intro i hi
    cases hitA : traceOn M A.1 i
    · have hisd : Subset.sdiff (traceOn M Bj.1) (traceOn M A.1) i = true := by simp [Subset.sdiff, hi, hitA]
      rw [hBjsd] at hisd
      simp only [Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hisd
      simp only [Y, Subset.insert, Subset.union, Bool.or_eq_true, decide_eq_true_eq]
      cases hisd with
      | inl h1 => exact Or.inr (Or.inl h1)
      | inr h2 => exact Or.inr (Or.inr (Or.inr h2))
    · have hiS := hBjsub i hi
      simp only [Sx, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
        decide_eq_true_eq, Bool.and_eq_true] at hiS
      have hne_m : i ≠ pickMiss xi := fun heq => by subst heq; rw [hi] at hmi_notBj; cases hmi_notBj
      rcases hiS with rfl | (⟨hnea, _⟩ | hiE)
      · rw [hitA] at hxjX; cases hxjX.1.2
      · simp only [Y, A2, Subset.insert, Subset.union, Subset.erase, Bool.or_eq_true,
          decide_eq_true_eq, Bool.and_eq_true]
        exact Or.inr (Or.inr (Or.inl ⟨by simp [hne_m], hnea, hitA⟩))
      · have := hEM' i hiE; simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at this
        rw [hitA] at this; cases this.2
  obtain ⟨_, _, _, huniq⟩ := hsys.cover Y hY_subM hY_card
  exact hBiBj_ne ((huniq Bi hBiC hBi_Y).trans (huniq Bj hBjC hBj_Y).symm)

/-- Explicit corollary: `m ≥ 3 * k` is impossible for ALL `k ≥ 2`. -/
theorem trace_impossible_ge_3k {n k : Nat} {M : Subset n} {C : List (KVertex n k)}
    (hk : 2 ≤ k) (hm : 3 * k ≤ Subset.card M) (hC2 : 2 ≤ C.length) :
    ¬ ExactTraceSystem n k M C :=
  trace_impossible_ge_2k_add_1 hk (by omega) hC2

/-! ## Section 3: Adjacent-`s`-Set Trace Union Lemma -/

/-- **Adjacent-`s`-Set Trace Union Lemma:**
In any `ExactTraceSystem` on `M` with `k + 1 ≤ |M|` (`s = |M| - k ≥ 1`) and `|C| ≥ 2`,
there exist two distinct `T1, T2 ∈ C` with `|tau(T1) ∪ tau(T2)| ≤ max k (|M| - k + 1)`. -/
theorem adjacent_s_set_trace_union {n k : Nat} {M : Subset n} {C : List (KVertex n k)}
    (hsys : ExactTraceSystem n k M C) (hk : 1 ≤ k) (hm : k + 1 ≤ Subset.card M) (hC2 : 2 ≤ C.length) :
    ∃ T1 ∈ C, ∃ T2 ∈ C, T1 ≠ T2 ∧
      Subset.card (Subset.union (traceOn M T1.1) (traceOn M T2.1)) ≤ max k (Subset.card M - k + 1) := by
  obtain ⟨S0, hS0M, hS0card⟩ := Subset.exists_sub_of_card_le M (Subset.card M - k) (by omega)
  obtain ⟨T1, hT1C, hT1sub, _⟩ := hsys.cover S0 hS0M hS0card
  by_cases hemp : Subset.card (traceOn M T1.1) = 0
  · obtain ⟨T2, hT2C, h12⟩ := list_extract_other hsys.nodup hC2 T1
    refine ⟨T1, hT1C, T2, hT2C, h12, ?_⟩
    have hule := Subset.card_union_le (traceOn M T1.1) (traceOn M T2.1)
    have h2le : Subset.card (traceOn M T2.1) ≤ k := by
      have := traceOn_card_le M T2.1; rw [T2.2] at this; exact this
    omega
  · obtain ⟨a, ha⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (traceOn M T1.1))
    have haS0 : S0 a = true := hT1sub a ha
    obtain ⟨x, hxM, hxS0⟩ := Subset.exists_mem_sdiff_of_card_lt hS0M (by omega)
    let S := Subset.insert x (Subset.erase a S0)
    have hSM : Subset.Sub S M := by
      intro i hi
      simp only [S, Subset.insert, Subset.erase, Bool.or_eq_true, decide_eq_true_eq,
        Bool.and_eq_true] at hi
      cases hi with
      | inl hix => subst hix; exact hxM
      | inr h2 => exact hS0M i h2.2
    have hScard : Subset.card S = Subset.card M - k := by
      have hx_er : Subset.erase a S0 x = false := by simp [Subset.erase, hxS0]
      change Subset.card (Subset.insert x (Subset.erase a S0)) = Subset.card M - k
      rw [Subset.card_insert_of_not_mem hx_er]
      have := Subset.card_erase_of_mem haS0
      omega
    obtain ⟨T2, hT2C, hT2sub, _⟩ := hsys.cover S hSM hScard
    have h12 : T1 ≠ T2 := by
      intro heq; subst heq
      have hSa := hT2sub a ha
      simp only [S, Subset.insert, Subset.erase, Bool.or_eq_true, decide_eq_true_eq,
        Bool.and_eq_true, decide_true, Bool.not_true] at hSa
      rcases hSa with hax | ⟨hfl, _⟩
      · rw [hax] at haS0; rw [hxS0] at haS0; cases haS0
      · cases hfl
    have hu_sub : Subset.Sub (Subset.union (traceOn M T1.1) (traceOn M T2.1)) (Subset.insert x S0) := by
      intro i hi
      simp only [Subset.union, Bool.or_eq_true] at hi
      simp only [Subset.insert, Bool.or_eq_true, decide_eq_true_eq]
      cases hi with
      | inl h1 => exact Or.inr (hT1sub i h1)
      | inr h2 =>
        have hiS := hT2sub i h2
        simp only [S, Subset.insert, Subset.erase, Bool.or_eq_true, decide_eq_true_eq,
          Bool.and_eq_true] at hiS
        cases hiS with
        | inl hix => exact Or.inl hix
        | inr her => exact Or.inr her.2
    have hle := Subset.card_le_of_sub hu_sub
    rw [Subset.card_insert_of_not_mem hxS0, hS0card] at hle
    exact ⟨T1, hT1C, T2, hT2C, h12, by omega⟩

/-! ## Section 4: Singleton-Hitting / Padding Lemma -/

def surviving {n k : Nat} (c : KVertex n k -> Nat) (S : Subset n) (col : Nat) : List (KVertex n k) :=
  (allKVertices n k).filter (fun T => decide (c T = col ∧ Subset.Disj S T.1))

def numNonempty {n k : Nat} (c : KVertex n k -> Nat) (q : Nat) (S : Subset n) : Nat :=
  ((List.finRange q).filter (fun j => decide (0 < (surviving c S (j.val + 1)).length))).length

theorem surviving_sub_of_sub {n k : Nat} (c : KVertex n k -> Nat)
    {S S' : Subset n} (hsub : Subset.Sub S S') (col : Nat) (T : KVertex n k)
    (hT : T ∈ surviving c S' col) : T ∈ surviving c S col := by
  have h1 := (List.mem_filter.mp hT).2
  simp only [decide_eq_true_eq] at h1
  refine List.mem_filter.mpr ⟨mem_allKVertices T, ?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨h1.1, fun i hiS => h1.2 i (hsub i hiS)⟩

theorem numNonempty_lt_of_kill {n k : Nat} (c : KVertex n k -> Nat) (q : Nat)
    {S S' : Subset n} (hsub : Subset.Sub S S')
    (j0 : Fin q) (hpos : 0 < (surviving c S (j0.val + 1)).length)
    (hzero : (surviving c S' (j0.val + 1)).length = 0) :
    numNonempty c q S' + 1 ≤ numNonempty c q S := by
  unfold numNonempty
  let lS := (List.finRange q).filter (fun j => decide (0 < (surviving c S (j.val + 1)).length))
  let lS' := (List.finRange q).filter (fun j => decide (0 < (surviving c S' (j.val + 1)).length))
  have hnd' : lS'.Nodup := (List.nodup_finRange q).filter _
  have hnd : lS.Nodup := (List.nodup_finRange q).filter _
  have hj0_in : j0 ∈ lS := List.mem_filter.mpr ⟨List.mem_finRange j0, by simp [hpos]⟩
  have hsub_list : ∀ j ∈ lS', j ∈ lS.filter (fun x => decide (x ≠ j0)) := by
    intro j hj
    have hj_pos' : 0 < (surviving c S' (j.val + 1)).length := by
      have := (List.mem_filter.mp hj).2; simp at this; exact this
    have hj_ne : j ≠ j0 := fun heq => by subst heq; omega
    have hj_pos : 0 < (surviving c S (j.val + 1)).length := by
      cases hs : surviving c S' (j.val + 1) with
      | nil => rw [hs] at hj_pos'; simp at hj_pos'
      | cons T _ =>
        have hT : T ∈ surviving c S' (j.val + 1) := by rw [hs]; exact List.mem_cons_self
        exact List.length_pos_of_mem (surviving_sub_of_sub c hsub _ T hT)
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj_pos]⟩, by simp [hj_ne]⟩
  have hle := Subset.nodup_length_le_of_subset lS' (lS.filter (fun x => decide (x ≠ j0))) hnd' hsub_list
  have hdrop := length_filter_ne_of_mem lS j0 hnd hj0_in
  change lS'.length + 1 ≤ lS.length
  omega

theorem exists_protected_union {n k q : Nat} (c : KVertex n k -> Nat) (S : Subset n) :
    ∀ (cols : List (Fin q)),
      (∀ j ∈ cols, 2 ≤ (surviving c S (j.val + 1)).length) ->
      ∃ W : Subset n, Subset.Disj S W ∧ Subset.card W ≤ 2 * k * cols.length ∧
        ∀ j ∈ cols, ∃ A B : KVertex n k, A ≠ B ∧ c A = j.val + 1 ∧ c B = j.val + 1 ∧
          Subset.Sub A.1 W ∧ Subset.Sub B.1 W := by
  intro cols
  induction cols with
  | nil =>
    intro _
    exact ⟨Subset.empty, fun _ _ => rfl, by simp [Subset.card_empty], fun _ h => by cases h⟩
  | cons j tl ih =>
    intro hge2
    obtain ⟨Wtl, hdisj_tl, hcard_tl, hprot_tl⟩ := ih (fun x hx => hge2 x (List.mem_cons_of_mem j hx))
    have hj_ge2 := hge2 j List.mem_cons_self
    have hnd : (surviving c S (j.val + 1)).Nodup := (nodup_allKVertices n k).filter _
    obtain ⟨A, B, hA_mem, hB_mem, hAB⟩ := list_extract_two hnd hj_ge2
    have hA_cond := (List.mem_filter.mp hA_mem).2; simp only [decide_eq_true_eq] at hA_cond
    have hB_cond := (List.mem_filter.mp hB_mem).2; simp only [decide_eq_true_eq] at hB_cond
    let W := Subset.union (Subset.union A.1 B.1) Wtl
    refine ⟨W, ?_, ?_, ?_⟩
    · intro i hiS
      simp only [W, Subset.union, hA_cond.2 i hiS, hB_cond.2 i hiS, hdisj_tl i hiS, Bool.or_false]
    · have h1 := Subset.card_union_le (Subset.union A.1 B.1) Wtl
      have h2 := Subset.card_union_le A.1 B.1
      rw [A.2, B.2] at h2
      change Subset.card (Subset.union (Subset.union A.1 B.1) Wtl) ≤ 2 * k * (tl.length + 1)
      rw [Nat.mul_succ]; omega
    · intro x hx
      cases hx with
      | head =>
        exact ⟨A, B, hAB, hA_cond.1, hB_cond.1,
          fun i hi => by simp [W, Subset.union, hi],
          fun i hi => by simp [W, Subset.union, hi]⟩
      | tail _ hxtl =>
        obtain ⟨A', B', hne', hcA', hcB', hsubA', hsubB'⟩ := hprot_tl x hxtl
        exact ⟨A', B', hne', hcA', hcB',
          fun i hi => by simp [W, Subset.union, hsubA' i hi],
          fun i hi => by simp [W, Subset.union, hsubB' i hi]⟩

theorem singleton_hit_loop {n k q : Nat} {c : KVertex n k -> Nat}
    (hc : IsPartialCFON n k q c) (hq1 : 1 ≤ q) (hqk : q ≤ k) (hn : (2 * q - 1) * k ≤ n) :
    ∀ (r : Nat) (S : Subset n),
      numNonempty c q S = r -> r ≤ q - 1 -> Subset.card S + r ≤ q -> False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro S hr hr_le hSr
    cases hfind : (List.finRange q).find? (fun j => decide ((surviving c S (j.val + 1)).length = 1)) with
    | some j0 =>
      have hlen1 : (surviving c S (j0.val + 1)).length = 1 := by
        have := List.find?_some hfind; simp only [decide_eq_true_eq] at this; exact this
      cases hs : surviving c S (j0.val + 1) with
      | nil => rw [hs] at hlen1; simp at hlen1
      | cons T0 rest =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => rw [hs] at hlen1; simp at hlen1
        have hT0_mem : T0 ∈ surviving c S (j0.val + 1) := by rw [hs]; exact List.mem_cons_self
        have hT0_cond := (List.mem_filter.mp hT0_mem).2; simp only [decide_eq_true_eq] at hT0_cond
        have hk_pos : 0 < k := by have := j0.isLt; omega
        obtain ⟨x, hxT0⟩ := Subset.exists_mem_of_card_pos (by rw [T0.2]; exact hk_pos)
        have hxS : S x = false := Subset.disj_symm hT0_cond.2 x hxT0
        let S' := Subset.insert x S
        have hSS' : Subset.Sub S S' := fun i hi => by simp [S', Subset.insert, hi]
        have hS'_card : Subset.card S' = Subset.card S + 1 := Subset.card_insert_of_not_mem hxS
        have hzero' : (surviving c S' (j0.val + 1)).length = 0 := by
          rw [List.length_eq_zero_iff]
          unfold surviving
          rw [List.filter_eq_nil_iff]
          intro T _
          simp only [decide_eq_true_eq, not_and]
          intro hcT hdisj'
          have hT_old : T ∈ surviving c S (j0.val + 1) :=
            surviving_sub_of_sub c hSS' _ T (List.mem_filter.mpr ⟨mem_allKVertices T, by simp [hcT, hdisj']⟩)
          rw [hs, hrest_nil, List.mem_singleton] at hT_old
          subst hT_old
          have h1 := hdisj' x (by simp [S', Subset.insert])
          rw [hxT0] at h1; cases h1
        have hlt := numNonempty_lt_of_kill c q hSS' j0 (by omega) hzero'
        exact ih (numNonempty c q S') (by omega) S' rfl (by omega) (by omega)
    | none =>
      let liveCols := (List.finRange q).filter (fun j => decide (0 < (surviving c S (j.val + 1)).length))
      have hlive_len : liveCols.length = r := hr
      have hge2 : ∀ j ∈ liveCols, 2 ≤ (surviving c S (j.val + 1)).length := by
        intro j hj
        have hpos : 0 < (surviving c S (j.val + 1)).length := by
          have := (List.mem_filter.mp hj).2; simp at this; exact this
        have hne1 : (surviving c S (j.val + 1)).length ≠ 1 := by
          have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
          simp at hnone; exact hnone
        omega
      obtain ⟨W, hSW, hWcard, hprot⟩ := exists_protected_union c S liveCols hge2
      rw [hlive_len] at hWcard
      have hpad_avail : k - Subset.card S ≤ Subset.card (Subset.compl (Subset.union S W)) := by
        rw [card_compl_eq, Subset.card_union_of_disj hSW]
        have hmul : 2 * k * r ≤ 2 * k * (q - 1) := Nat.mul_le_mul_left (2 * k) hr_le
        have h2q := mul_two_pred_add_k k q hq1
        omega
      obtain ⟨P, hPsub, hPcard⟩ := Subset.exists_sub_of_card_le (Subset.compl (Subset.union S W))
        (k - Subset.card S) hpad_avail
      have hdisj_SP : Subset.Disj S P := by
        intro i hiS
        cases hiP : P i
        · rfl
        · have := hPsub i hiP; simp [Subset.compl, Subset.union, hiS] at this
      have hXcard : Subset.card (Subset.union S P) = k := by
        rw [Subset.card_union_of_disj hdisj_SP, hPcard]; omega
      let X : KVertex n k := ⟨Subset.union S P, hXcard⟩
      have hSX : Subset.Sub S X.1 := fun i hi => by simp [X, Subset.union, hi]
      have hXW : Subset.Disj X.1 W := by
        intro i hiX
        simp only [X, Subset.union, Bool.or_eq_true] at hiX
        cases hiX with
        | inl hiS => exact hSW i hiS
        | inr hiP =>
          have := hPsub i hiP
          simp only [Subset.compl, Subset.union, Bool.not_eq_true', Bool.or_eq_false_iff] at this
          exact this.2
      obtain ⟨col, hcol1, hcolq, Y, hXY, hcY, huniq⟩ := hc.2 X
      let j : Fin q := ⟨col - 1, by omega⟩
      have hj_val : j.val + 1 = col := by simp [j]; omega
      have hY_surv : Y ∈ surviving c S (j.val + 1) := by
        refine List.mem_filter.mpr ⟨mem_allKVertices Y, ?_⟩
        simp only [decide_eq_true_eq, hj_val, hcY, true_and]
        exact fun i hiS => hXY i (hSX i hiS)
      have hj_live : j ∈ liveCols :=
        List.mem_filter.mpr ⟨List.mem_finRange j, by simp [List.length_pos_of_mem hY_surv]⟩
      obtain ⟨A, B, hAB, hcA, hcB, hAW, hBW⟩ := hprot j hj_live
      rw [hj_val] at hcA hcB
      have hXA : KAdj X A := disj_of_sub_disj hXW hAW
      have hXB : KAdj X B := disj_of_sub_disj hXW hBW
      exact hAB ((huniq A hXA hcA).trans (huniq B hXB hcB).symm)

/-- **Singleton-Hitting / Padding Lemma:**
For ALL `k ≥ 1, 1 ≤ q ≤ k, n ≥ (2 * q - 1) * k`, every color class in a partial `q`-coloring
of `K(n, k)` has size at least 2! -/
theorem padding_every_class_ge_two {n k q : Nat} {c : KVertex n k -> Nat}
    (hc : IsPartialCFON n k q c) (hq1 : 1 ≤ q) (hqk : q ≤ k) (hn : (2 * q - 1) * k ≤ n) :
    ∀ col : Nat, 1 ≤ col -> col ≤ q ->
      2 ≤ ((allKVertices n k).filter (fun T => decide (c T = col))).length := by
  intro col hcol1 hcolq
  let j0 : Fin q := ⟨col - 1, by omega⟩
  have hj0_val : j0.val + 1 = col := by simp [j0]; omega
  have hsurv_empty : ∀ j : Fin q,
      surviving c (Subset.empty (n := n)) (j.val + 1) =
        (allKVertices n k).filter (fun T => decide (c T = j.val + 1)) := by
    intro j
    unfold surviving; congr 1; funext T
    have hdisj : Subset.Disj (Subset.empty (n := n)) T.1 := fun _ h => by simp [Subset.empty] at h
    simp [hdisj]
  by_cases hge2 : 2 ≤ ((allKVertices n k).filter (fun T => decide (c T = col))).length
  · exact hge2
  · exfalso
    have hle1 : (surviving c (Subset.empty (n := n)) (j0.val + 1)).length ≤ 1 := by
      rw [hsurv_empty j0, hj0_val]; omega
    cases hlen : (surviving c (Subset.empty (n := n)) (j0.val + 1)).length with
    | zero =>
      have hne_le : numNonempty c q (Subset.empty (n := n)) ≤ q - 1 := by
        unfold numNonempty
        have hsub : ∀ j ∈ (List.finRange q).filter (fun j => decide (0 < (surviving c Subset.empty (j.val + 1)).length)),
            j ∈ (List.finRange q).filter (fun j => decide (j ≠ j0)) := by
          intro j hj
          have hpos : 0 < (surviving c Subset.empty (j.val + 1)).length := by
            have := (List.mem_filter.mp hj).2; simp at this; exact this
          have hne : j ≠ j0 := fun heq => by subst heq; omega
          exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hne]⟩
        have hle := Subset.nodup_length_le_of_subset _ _ ((List.nodup_finRange q).filter _) hsub
        rw [length_finRange_filter_ne_one j0] at hle
        exact hle
      exact singleton_hit_loop hc hq1 hqk hn (numNonempty c q Subset.empty) Subset.empty rfl hne_le
        (by rw [Subset.card_empty]; omega)
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      cases hs : surviving c (Subset.empty (n := n)) (j0.val + 1) with
      | nil => rw [hs] at hlen; simp at hlen
      | cons T0 rest =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => rw [hs] at hlen; simp at hlen
        obtain ⟨x, hxT0⟩ := Subset.exists_mem_of_card_pos (by rw [T0.2]; omega)
        let S1 := Subset.singleton x
        have hzero1 : (surviving c S1 (j0.val + 1)).length = 0 := by
          rw [List.length_eq_zero_iff]
          unfold surviving
          rw [List.filter_eq_nil_iff]
          intro T _
          simp only [decide_eq_true_eq, not_and]
          intro hcT hdisj1
          have hT_old : T ∈ surviving c Subset.empty (j0.val + 1) := by
            rw [hsurv_empty j0]; exact List.mem_filter.mpr ⟨mem_allKVertices T, by simp [hcT]⟩
          rw [hs, hrest_nil, List.mem_singleton] at hT_old
          subst hT_old
          have h1 := hdisj1 x (by simp [S1, Subset.singleton])
          rw [hxT0] at h1; cases h1
        have hne_le : numNonempty c q S1 ≤ q - 1 := by
          unfold numNonempty
          have hsub : ∀ j ∈ (List.finRange q).filter (fun j => decide (0 < (surviving c S1 (j.val + 1)).length)),
              j ∈ (List.finRange q).filter (fun j => decide (j ≠ j0)) := by
            intro j hj
            have hpos : 0 < (surviving c S1 (j.val + 1)).length := by
              have := (List.mem_filter.mp hj).2; simp at this; exact this
            have hne : j ≠ j0 := fun heq => by subst heq; omega
            exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hne]⟩
          have hle := Subset.nodup_length_le_of_subset _ _ ((List.nodup_finRange q).filter _) hsub
          rw [length_finRange_filter_ne_one j0] at hle
          exact hle
        exact singleton_hit_loop hc hq1 hqk hn (numNonempty c q S1) S1 rfl hne_le
          (by change Subset.card (Subset.singleton x) + _ ≤ q; rw [Subset.card_singleton]; omega)

/-! ## Section 5: General-`k` Threshold `n ≥ 2 * q * k + 1` and `q = 2` at `n ≥ 4 * k` -/

/-- **General-`k`, General-`q` Partial Threshold (`n ≥ 2 * q * k + 1`):**
For ALL `k ≥ 2`, `1 ≤ q ≤ k`, `n ≥ 2 * q * k + 1`: `P(n, k) ≥ q + 1`! -/
theorem partial_lower_2qk_add_1 {n k q : Nat} (hk : 2 ≤ k) (hq1 : 1 ≤ q) (hqk : q ≤ k)
    (hn : 2 * q * k + 1 ≤ n) :
    ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k q c := by
  intro ⟨c, hc⟩
  have hpad : (2 * q - 1) * k ≤ n := by
    have : (2 * q - 1) * k ≤ 2 * q * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hge2 := padding_every_class_ge_two hc hq1 hqk hpad
  let protCols := (List.finRange q).filter (fun j => decide (j.val + 1 ≠ q))
  have hprot_len : protCols.length = q - 1 := by
    have heq : protCols = (List.finRange q).filter (fun j => decide (j ≠ ⟨q - 1, by omega⟩)) := by
      unfold protCols; congr 1; funext j
      by_cases h : j.val + 1 = q
      · have hj : j = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [hj]; omega
      · have hj : j ≠ ⟨q - 1, by omega⟩ := fun heq => h (by
          have hv : j.val = q - 1 := congrArg Fin.val heq
          omega)
        simp [h, hj]
    rw [heq, length_finRange_filter_ne_one]
  have hsurv_ge2 : ∀ j ∈ protCols, 2 ≤ (surviving c (Subset.empty (n := n)) (j.val + 1)).length := by
    intro j _
    have hdisj : ∀ T : KVertex n k, Subset.Disj (Subset.empty (n := n)) T.1 :=
      fun _ _ h => by simp [Subset.empty] at h
    have heq : surviving c (Subset.empty (n := n)) (j.val + 1) =
        (allKVertices n k).filter (fun T => decide (c T = j.val + 1)) := by
      unfold surviving; congr 1; funext T; simp [hdisj T]
    rw [heq]
    exact hge2 (j.val + 1) (by omega) (by have := j.isLt; omega)
  obtain ⟨U, _, hUcard, hprot⟩ := exists_protected_union c Subset.empty protCols hsurv_ge2
  rw [hprot_len] at hUcard
  have hMcard : 2 * k + 1 ≤ Subset.card (Subset.compl U) := by
    rw [card_compl_eq]
    have hmul := mul_two_pred k q hq1
    omega
  have hsys : ExactTraceSystem n k (Subset.compl U)
      ((allKVertices n k).filter (fun T => decide (c T = q))) := by
    refine exactTraceSystem_of_protected hc q U (by omega) ?_
    intro col hcol1 hcolq hne
    let j : Fin q := ⟨col - 1, by omega⟩
    have hj_val : j.val + 1 = col := by simp [j]; omega
    have hj_in : j ∈ protCols :=
      List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj_val, hne]⟩
    obtain ⟨A, B, hAB, hcA, hcB, hAU, hBU⟩ := hprot j hj_in
    rw [hj_val] at hcA hcB
    exact ⟨A, B, hAB, hcA, hcB, hAU, hBU⟩
  exact trace_impossible_ge_2k_add_1 hk hMcard (hge2 q hq1 (Nat.le_refl q)) hsys

/-- **General-`k` Improved Partial Threshold (`n ≥ 2k^2 + 1`):**
Beats Algorithmica 2024's `2k^2 + k` for ALL `k ≥ 2`! -/
theorem partial_lower_2k2_add_1 {n k : Nat} (hk : 2 ≤ k) (hn : 2 * k * k + 1 ≤ n) :
    ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k k c :=
  partial_lower_2qk_add_1 hk (by omega) (Nat.le_refl k) hn

/-- **General-`k` Improved Full Threshold (`n ≥ 2k^2 + 1`):**
Improves the routine quadratic repair `2k^2 + 3k` of 2019 Theorem 19 down to `2k^2 + 1` for ALL `k ≥ 2`. -/
theorem full_lower_2k2_add_1 {n k : Nat} (hk : 2 ≤ k) (hn : 2 * k * k + 1 ≤ n) :
    ¬ ∃ c : KVertex n k -> Nat, IsFullCFON n k (k + 1) c := by
  have htr : k * k + k + 2 ≤ n := by
    have hk2 : k + 1 ≤ k * k := by
      have h1 : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
      omega
    have : 2 * k * k = k * k + k * k := by rw [Nat.two_mul, Nat.add_mul]
    omega
  exact partial_to_full_transfer_general hk htr (partial_lower_2k2_add_1 hk hn)

/-- **General-`k`, `q = 2` Analytical Threshold (`n ≥ 4 * k`):**
For ALL `k ≥ 2` and ALL `n ≥ 4 * k`, `P(n, k) ≥ 3`! (Purely analytical, zero SAT!) -/
theorem partial_lower_q2_4k {n k : Nat} (hk : 2 ≤ k) (hn : 4 * k ≤ n) :
    ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k 2 c := by
  by_cases hn1 : 4 * k + 1 ≤ n
  · exact partial_lower_2qk_add_1 (q := 2) hk (by omega) hk (by omega)
  · have hneq : n = 4 * k := by omega
    intro ⟨c, hc⟩
    have hge2 := padding_every_class_ge_two hc (by omega) hk (by omega)
    let C1 := (allKVertices n k).filter (fun T => decide (c T = 1))
    let C2 := (allKVertices n k).filter (fun T => decide (c T = 2))
    have hC1_ge2 : 2 ≤ C1.length := hge2 1 (by omega) (by omega)
    have hC2_ge2 : 2 ≤ C2.length := hge2 2 (by omega) (by omega)
    have hC1_nd : C1.Nodup := (nodup_allKVertices n k).filter _
    have hC2_nd : C2.Nodup := (nodup_allKVertices n k).filter _
    -- Both C1 and C2 must be matchings (else protecting intersecting pair gives |M| >= 2k + 1)!
    have hmatch_gen : ∀ (col1 col2 : Nat), (col1 = 1 ∧ col2 = 2) ∨ (col1 = 2 ∧ col2 = 1) ->
        ∀ A ∈ (allKVertices n k).filter (fun T => decide (c T = col1)),
        ∀ B ∈ (allKVertices n k).filter (fun T => decide (c T = col1)),
        A ≠ B -> Subset.Disj A.1 B.1 := by
      intro col1 col2 hcols A hA B hB hAB
      by_cases hdisj : Subset.Disj A.1 B.1
      · exact hdisj
      · exfalso
        have hmeet : 0 < Subset.card (Subset.inter A.1 B.1) := by
          cases hfind : (List.finRange n).find? (fun i => A.1 i && B.1 i) with
          | some i =>
            have h := List.find?_some hfind
            simp only [Bool.and_eq_true] at h
            have h1 : Subset.card (Subset.singleton i) ≤ Subset.card (Subset.inter A.1 B.1) :=
              Subset.card_le_of_sub (fun j hj => by
                simp [Subset.singleton] at hj; subst hj; simp [Subset.inter, h.1, h.2])
            rw [Subset.card_singleton] at h1; omega
          | none =>
            exfalso; apply hdisj; intro i hiA
            cases hiB : B.1 i
            · rfl
            · have := List.find?_eq_none.mp hfind i (List.mem_finRange i)
              simp [hiA, hiB] at this
        have hUcard : Subset.card (Subset.union A.1 B.1) ≤ 2 * k - 1 := by
          have h1 := Subset.card_union_add_card_inter A.1 B.1
          rw [A.2, B.2] at h1; omega
        have hMcard : 2 * k + 1 ≤ Subset.card (Subset.compl (Subset.union A.1 B.1)) := by
          rw [card_compl_eq]; omega
        have hcA : c A = col1 := by have := (List.mem_filter.mp hA).2; simp at this; exact this
        have hcB : c B = col1 := by have := (List.mem_filter.mp hB).2; simp at this; exact this
        have hsys := exactTraceSystem_of_protected hc col2 (Subset.union A.1 B.1) (by omega)
          (fun col h1 h2 hne => by
            have hcol_eq : col = col1 := by omega
            subst hcol_eq
            exact ⟨A, B, hAB, hcA, hcB, fun i hi => by simp [Subset.union, hi],
              fun i hi => by simp [Subset.union, hi]⟩)
        exact trace_impossible_ge_2k_add_1 hk hMcard (hge2 col2 (by omega) (by omega)) hsys
    have hmatch_C1 := hmatch_gen 1 2 (Or.inl ⟨rfl, rfl⟩)
    have hmatch_C2 := hmatch_gen 2 1 (Or.inr ⟨rfl, rfl⟩)
    -- Protect two distinct vertices A1, B1 ∈ C1: |U| = 2k, |M| = 2k.
    obtain ⟨A1, B1, hA1, hB1, hA1B1⟩ := list_extract_two hC1_nd hC1_ge2
    have hUcard : Subset.card (Subset.union A1.1 B1.1) = 2 * k := by
      rw [Subset.card_union_of_disj (hmatch_C1 A1 hA1 B1 hB1 hA1B1), A1.2, B1.2]; omega
    have hMcard : Subset.card (Subset.compl (Subset.union A1.1 B1.1)) = 2 * k := by
      rw [card_compl_eq, hUcard]; omega
    have hcA1 : c A1 = 1 := by have := (List.mem_filter.mp hA1).2; simp at this; exact this
    have hcB1 : c B1 = 1 := by have := (List.mem_filter.mp hB1).2; simp at this; exact this
    have hsys := exactTraceSystem_of_protected hc 2 (Subset.union A1.1 B1.1) (by omega)
      (fun col h1 h2 hne => by
        have hcol1 : col = 1 := by omega
        subst hcol1
        exact ⟨A1, B1, hA1B1, hcA1, hcB1, fun i hi => by simp [Subset.union, hi],
          fun i hi => by simp [Subset.union, hi]⟩)
    generalize hM_def : Subset.compl (Subset.union A1.1 B1.1) = M at hMcard hsys
    have htr_disj : ∀ T1 ∈ C2, ∀ T2 ∈ C2, T1 ≠ T2 -> Subset.Disj (traceOn M T1.1) (traceOn M T2.1) := by
      intro T1 h1 T2 h2 hne i hi1
      simp only [traceOn, Subset.inter, Bool.and_eq_true] at hi1 ⊢
      have := hmatch_C2 T1 h1 T2 h2 hne i hi1.1
      simp [this]
    have htr_pos : ∀ T ∈ C2, 1 ≤ Subset.card (traceOn M T.1) := by
      intro T hT
      obtain ⟨T', hT', hne⟩ := list_extract_other hC2_nd hC2_ge2 T
      have hub := trace_union_bound hsys (by omega) hT hT' hne
      have hle := Subset.card_union_le (traceOn M T.1) (traceOn M T'.1)
      have hT'le : Subset.card (traceOn M T'.1) ≤ k := by
        have := traceOn_card_le M T'.1; rw [T'.2] at this; exact this
      omega
    have hsum_disj : (C2.map (fun T => Subset.card (traceOn M T.1))).sum ≤ Subset.card M := by
      have haux : ∀ (l : List (KVertex n k)), l.Nodup -> (∀ T ∈ l, T ∈ C2) ->
          Subset.card (fun i => l.any (fun T => traceOn M T.1 i)) =
            (l.map (fun T => Subset.card (traceOn M T.1))).sum := by
        intro l
        induction l with
        | nil => intro _ _; exact Subset.card_empty
        | cons a tl ih =>
          intro hnd' hsub'
          have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd'
          have hdisj : Subset.Disj (traceOn M a.1) (fun i => tl.any (fun T => traceOn M T.1 i)) := by
            intro i hia
            cases hany : tl.any (fun T => traceOn M T.1 i)
            · exact hany
            · rw [List.any_eq_true] at hany
              obtain ⟨b, hbtl, hib⟩ := hany
              have hab : a ≠ b := fun heq => hnot (heq ▸ hbtl)
              have h1 := htr_disj a (hsub' a List.mem_cons_self) b (hsub' b (List.mem_cons_of_mem a hbtl)) hab i hia
              rw [h1] at hib; cases hib
          have hu : (fun i => (a :: tl).any (fun T => traceOn M T.1 i)) =
              Subset.union (traceOn M a.1) (fun i => tl.any (fun T => traceOn M T.1 i)) := by
            apply Subset.ext; intro i; simp [List.any_cons, Subset.union]
          rw [hu, Subset.card_union_of_disj hdisj, ih hnd_tl (fun T hT => hsub' T (List.mem_cons_of_mem a hT))]
          simp only [List.map_cons, List.sum_cons]
      rw [← haux C2 hC2_nd (fun _ h => h)]
      refine Subset.card_le_of_sub (fun i hi => ?_)
      rw [List.any_eq_true] at hi
      obtain ⟨T, _, hiT⟩ := hi
      exact traceOn_sub_M M T.1 i hiT
    -- Prove C2.length <= k!
    have hC2_le_k : C2.length ≤ k := by
      by_cases hsing : ∃ T1 ∈ C2, Subset.card (traceOn M T1.1) = 1
      · obtain ⟨T1, hT1, hcard1⟩ := hsing
        have hge_k : ∀ T2 ∈ C2, T2 ≠ T1 -> k ≤ Subset.card (traceOn M T2.1) := by
          intro T2 hT2 hne
          have hub := trace_union_bound hsys (by omega) hT1 hT2 hne.symm
          have hle := Subset.card_union_le (traceOn M T1.1) (traceOn M T2.1)
          omega
        have hsum_lb : ∀ (l : List (KVertex n k)), l.Nodup -> T1 ∈ l -> (∀ T ∈ l, T ∈ C2) ->
            1 + (l.length - 1) * k ≤ (l.map (fun T => Subset.card (traceOn M T.1))).sum := by
          intro l
          induction l with
          | nil => intro _ hm _; cases hm
          | cons a tl ih =>
            intro hnd' hm hsub
            have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd'
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            by_cases ha : a = T1
            · subst ha
              rw [hcard1, Nat.add_sub_cancel]
              have htl_lb : tl.length * k ≤ (tl.map (fun T => Subset.card (traceOn M T.1))).sum := by
                have := list_map_sum_le tl (fun _ => k) (fun T => Subset.card (traceOn M T.1))
                  (fun T hT => hge_k T (hsub T (List.mem_cons_of_mem a hT)) (fun heq => hnot (heq ▸ hT)))
                rw [sum_const_eq_mul] at this; exact this
              omega
            · have htl_m : T1 ∈ tl := by
                cases hm with
                | head => exact absurd rfl ha
                | tail _ h => exact h
              have hih := ih hnd_tl htl_m (fun T hT => hsub T (List.mem_cons_of_mem a hT))
              have ha_k := hge_k a (hsub a List.mem_cons_self) ha
              have htl_pos : 1 ≤ tl.length := List.length_pos_of_mem htl_m
              have hmul : tl.length * k = (tl.length - 1) * k + k := by
                have htl_eq : tl.length = (tl.length - 1) + 1 := by omega
                calc tl.length * k = ((tl.length - 1) + 1) * k := by rw [← htl_eq]
                  _ = (tl.length - 1) * k + 1 * k := by rw [Nat.add_mul]
                  _ = (tl.length - 1) * k + k := by rw [Nat.one_mul]
              rw [Nat.add_sub_cancel]
              omega
        have hlb := hsum_lb C2 hC2_nd hT1 (fun _ h => h)
        have hlt2 : C2.length - 1 < 2 := by
          by_cases h : C2.length - 1 < 2
          · exact h
          · have hge : 2 * k ≤ (C2.length - 1) * k := Nat.mul_le_mul_right k (by omega)
            omega
        omega
      · have hlb : 2 * C2.length ≤ (C2.map (fun T => Subset.card (traceOn M T.1))).sum := by
          have := list_map_sum_le C2 (fun _ => 2) (fun T => Subset.card (traceOn M T.1)) (fun T hT => by
            have h1 := htr_pos T hT
            have hne1 : Subset.card (traceOn M T.1) ≠ 1 := fun h => hsing ⟨T, hT, h⟩
            omega)
          rw [sum_const_eq_mul, Nat.mul_comm] at this; exact this
        omega
    -- Pick 1 hitting point per trace -> |H| <= k -> M \ H has a k-subset Y containing NO trace!
    have hex_hit : ∀ (l : List (KVertex n k)), (∀ T ∈ l, T ∈ C2) ->
        ∃ H : Subset n, Subset.Sub H M ∧ Subset.card H ≤ l.length ∧
          ∀ T ∈ l, ∃ x : Fin n, traceOn M T.1 x = true ∧ H x = true := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨Subset.empty, fun _ h => by simp [Subset.empty] at h,
          by simp [Subset.card_empty], fun _ h => by cases h⟩
      | cons a tl ih =>
        intro hsub
        obtain ⟨Htl, hHtlM, hHtl_card, hHtl_hit⟩ := ih (fun T hT => hsub T (List.mem_cons_of_mem a hT))
        obtain ⟨xa, hxa⟩ := Subset.exists_mem_of_card_pos (htr_pos a (hsub a List.mem_cons_self))
        refine ⟨Subset.insert xa Htl, ?_, ?_, ?_⟩
        · intro i hi
          simp only [Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hi
          cases hi with
          | inl h => subst h; exact traceOn_sub_M M a.1 i hxa
          | inr h => exact hHtlM i h
        · have := Subset.card_insert_le xa Htl
          simp only [List.length_cons]; omega
        · intro T hT
          cases hT with
          | head => exact ⟨xa, hxa, by simp [Subset.insert]⟩
          | tail _ htl =>
            obtain ⟨x, hx1, hx2⟩ := hHtl_hit T htl
            exact ⟨x, hx1, by simp [Subset.insert, hx2]⟩
    obtain ⟨H, hHM, hHcard, hHhit⟩ := hex_hit C2 (fun _ h => h)
    have hsd_ge : k ≤ Subset.card (Subset.sdiff M H) := by rw [card_sdiff_of_sub hHM]; omega
    obtain ⟨Y, hYsub, hYcard⟩ := Subset.exists_sub_of_card_le (Subset.sdiff M H) k hsd_ge
    have hYM : Subset.Sub Y M := fun i hi => by
      have := hYsub i hi; simp only [Subset.sdiff, Bool.and_eq_true] at this; exact this.1
    obtain ⟨T0, hT0C, hT0Y, _⟩ := hsys.cover Y hYM (by omega)
    obtain ⟨x, hxT0, hxH⟩ := hHhit T0 hT0C
    have hxY := hT0Y x hxT0
    have hxsd := hYsub x hxY
    simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hxsd
    rw [hxH] at hxsd; cases hxsd.2

/-- Corollary: `P(n, 3) ≥ 3` for ALL `n ≥ 12` (100% analytical, zero SAT!). -/
theorem partial_k3_q2_n12 {n : Nat} (hn : 12 ≤ n) :
    ¬ ∃ c : KVertex n 3 -> Nat, IsPartialCFON n 3 2 c :=
  partial_lower_q2_4k (k := 3) (by omega) (by omega)

/-- Corollary: `P(n, 4) ≥ 3` for ALL `n ≥ 16`. -/
theorem partial_k4_q2_n16 {n : Nat} (hn : 16 ≤ n) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsPartialCFON n 4 2 c :=
  partial_lower_q2_4k (k := 4) (by omega) (by omega)

/-- Corollary: `F(n, 4) ≥ 4` for ALL `n ≥ 16` (via general-`k` `q = 3` transfer!). -/
theorem full_k4_q3_n16 {n : Nat} (hn : 16 ≤ n) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsFullCFON n 4 3 c :=
  transfer_k4_q3_n12 (by omega) (partial_k4_q2_n16 hn)

/-! ## Section 6: Swap-Loss Inequality & Padding-Barrier Threshold -/

def ValidProtChoice {n k q : Nat} (c : KVertex n k -> Nat)
    (col0 : Fin q) (Us : Fin q -> Subset n) : Prop :=
  (∀ j : Fin q, j ≠ col0 ->
    ∃ A B : KVertex n k, A ≠ B ∧ c A = j.val + 1 ∧ c B = j.val + 1 ∧ Us j = Subset.union A.1 B.1) ∧
  Us col0 = Subset.empty

theorem card_unionFin_validProt_le {n k q : Nat} {c : KVertex n k -> Nat}
    {col0 : Fin q} {Us : Fin q -> Subset n} (hval : ValidProtChoice c col0 Us) :
    Subset.card (unionFin Us) ≤ 2 * k * (q - 1) := by
  let P := (List.finRange q).filter (fun j => decide (j ≠ col0))
  have hP_len : P.length = q - 1 := length_finRange_filter_ne_one col0
  have hsub : Subset.Sub (unionFin Us) (fun x => (P.map Us).any (fun s => s x)) := by
    intro x hx; obtain ⟨j, hj⟩ := (mem_unionFin Us x).mp hx
    have hj0 : j ≠ col0 := fun heq => by subst heq; rw [hval.2] at hj; simp [Subset.empty] at hj
    rw [List.any_eq_true]
    exact ⟨Us j, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj0]⟩, rfl⟩, hj⟩
  have h1 := Nat.le_trans (Subset.card_le_of_sub hsub) (card_unionList_le (P.map Us))
  rw [List.map_map] at h1
  have h2 := list_map_sum_le P (Subset.card ∘ Us) (fun _ => 2 * k) (fun j hj => by
    have hj0 : j ≠ col0 := by have := (List.mem_filter.mp hj).2; simp at this; exact this
    obtain ⟨A, B, _, _, _, hUsj⟩ := hval.1 j hj0
    show Subset.card (Us j) ≤ 2 * k
    rw [hUsj]; have := Subset.card_union_le A.1 B.1; rw [A.2, B.2] at this; omega)
  rw [sum_const_eq_mul, hP_len, Nat.mul_comm] at h2
  exact Nat.le_trans h1 h2

theorem exists_min_prot_choice {n k q : Nat} {c : KVertex n k -> Nat}
    (hge2 : ∀ col : Nat, 1 ≤ col -> col ≤ q ->
      2 ≤ ((allKVertices n k).filter (fun T => decide (c T = col))).length)
    (hq1 : 1 ≤ q) :
    ∃ (col0 : Fin q) (Us : Fin q -> Subset n),
      ValidProtChoice c col0 Us ∧
      ∀ (col0' : Fin q) (Us' : Fin q -> Subset n),
        ValidProtChoice c col0' Us' ->
        Subset.card (unionFin Us) ≤ Subset.card (unionFin Us') := by
  have hex_some : ∃ (u : Nat), ∃ (col0 : Fin q) (Us : Fin q -> Subset n),
      ValidProtChoice c col0 Us ∧ Subset.card (unionFin Us) = u := by
    let col0 : Fin q := ⟨0, by omega⟩
    let pairOf (j : Fin q) : Subset n :=
      match (allKVertices n k).filter (fun T => decide (c T = j.val + 1)) with
      | A :: B :: _ => Subset.union A.1 B.1
      | _ => Subset.empty
    let Us : Fin q -> Subset n := fun j => if j = col0 then Subset.empty else pairOf j
    refine ⟨Subset.card (unionFin Us), col0, Us, ⟨?_, by simp [Us]⟩, rfl⟩
    intro j hj
    have hlen := hge2 (j.val + 1) (by omega) (by have := j.isLt; omega)
    cases hl : (allKVertices n k).filter (fun T => decide (c T = j.val + 1)) with
    | nil => rw [hl] at hlen; simp at hlen
    | cons A rest =>
      cases hr : rest with
      | nil => rw [hl, hr] at hlen; simp at hlen
      | cons B _ =>
        have hnd : ((allKVertices n k).filter (fun T => decide (c T = j.val + 1))).Nodup :=
          (nodup_allKVertices n k).filter _
        rw [hl, hr, List.nodup_cons] at hnd
        have hAB : A ≠ B := fun heq => by subst heq; exact hnd.1 List.mem_cons_self
        have hA_in : A ∈ (allKVertices n k).filter (fun T => decide (c T = j.val + 1)) := by
          rw [hl]; exact List.mem_cons_self
        have hB_in : B ∈ (allKVertices n k).filter (fun T => decide (c T = j.val + 1)) := by
          rw [hl, hr]; exact List.mem_cons_of_mem A List.mem_cons_self
        have hcA : c A = j.val + 1 := by have := (List.mem_filter.mp hA_in).2; simp at this; exact this
        have hcB : c B = j.val + 1 := by have := (List.mem_filter.mp hB_in).2; simp at this; exact this
        exact ⟨A, B, hAB, hcA, hcB, by simp [Us, hj, pairOf, hl, hr]⟩
  have hmin : ∀ (u : Nat), (∃ (col0 : Fin q) (Us : Fin q -> Subset n),
        ValidProtChoice c col0 Us ∧ Subset.card (unionFin Us) = u) ->
      ∃ (col0 : Fin q) (Us : Fin q -> Subset n), ValidProtChoice c col0 Us ∧
        ∀ (col0' : Fin q) (Us' : Fin q -> Subset n), ValidProtChoice c col0' Us' ->
          Subset.card (unionFin Us) ≤ Subset.card (unionFin Us') := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro ⟨col0, Us, hval, hcard⟩
      by_cases hbetter : ∃ (col0' : Fin q) (Us' : Fin q -> Subset n),
          ValidProtChoice c col0' Us' ∧ Subset.card (unionFin Us') < u
      · obtain ⟨col0', Us', hval', hlt'⟩ := hbetter
        exact ih (Subset.card (unionFin Us')) hlt' ⟨col0', Us', hval', rfl⟩
      · refine ⟨col0, Us, hval, ?_⟩
        intro col0' Us' hval'
        by_cases hle : u ≤ Subset.card (unionFin Us')
        · omega
        · exact absurd ⟨col0', Us', hval', by omega⟩ hbetter
  obtain ⟨u, hu⟩ := hex_some
  exact hmin u hu

/-- **Swap-Loss Inequality:**
For a minimum-union `(q - 1)`-protected choice `Us` (omitting `col0`) with total union `U`
and overlap `Δ = 2 * k * (q - 1) - |U|`, every two distinct `T1, T2` of color `col0 + 1` satisfy:
`(q - 1) * |T1 ∩ T2| + (q - 2) * |(T1 ∪ T2) ∩ U| ≤ 2 * Δ`. -/
theorem swap_loss_inequality {n k q : Nat} {c : KVertex n k -> Nat}
    (hq : 3 ≤ q) {col0 : Fin q} {Us : Fin q -> Subset n}
    (hval : ValidProtChoice c col0 Us)
    (hmin : ∀ (col0' : Fin q) (Us' : Fin q -> Subset n),
      ValidProtChoice c col0' Us' ->
      Subset.card (unionFin Us) ≤ Subset.card (unionFin Us'))
    {T1 T2 : KVertex n k} (hne : T1 ≠ T2) (hc1 : c T1 = col0.val + 1) (hc2 : c T2 = col0.val + 1) :
    (q - 1) * Subset.card (Subset.inter T1.1 T2.1) +
      (q - 2) * Subset.card (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us)) ≤
      2 * (2 * k * (q - 1) - Subset.card (unionFin Us)) := by
  let P := (List.finRange q).filter (fun j => decide (j ≠ col0))
  have hP_len : P.length = q - 1 := length_finRange_filter_ne_one col0
  let Uminus (i : Fin q) : Subset n :=
    fun x => ((List.finRange q).filter (fun j => decide (j ≠ i))).any (fun j => Us j x)
  have hsub_Ui : ∀ i : Fin q, Subset.Sub (Uminus i) (unionFin Us) := by
    intro i x hx; rw [mem_unionFin]; dsimp only [Uminus] at hx; rw [List.any_eq_true] at hx
    obtain ⟨j, _, hjx⟩ := hx; exact ⟨j, hjx⟩
  -- Per-index swap bound
  have hswap_i : ∀ i ∈ P,
      Subset.card (Subset.inter T1.1 T2.1) +
        Subset.card (Subset.inter (Subset.union T1.1 T2.1) (Uminus i)) +
        (Subset.card (unionFin Us) - Subset.card (Uminus i)) ≤ 2 * k := by
    intro i hiP
    have hi_ne : i ≠ col0 := by have := (List.mem_filter.mp hiP).2; simp at this; exact this
    let Us' : Fin q -> Subset n := fun j =>
      if j = i then Subset.empty
      else if j = col0 then Subset.union T1.1 T2.1
      else Us j
    have hval' : ValidProtChoice c i Us' := by
      refine ⟨?_, by simp [Us']⟩
      intro j hji
      by_cases hj0 : j = col0
      · subst hj0; exact ⟨T1, T2, hne, hc1, hc2, by simp [Us', hi_ne.symm]⟩
      · obtain ⟨A, B, hAB, hcA, hcB, hUsj⟩ := hval.1 j hj0
        exact ⟨A, B, hAB, hcA, hcB, by simp [Us', hji, hj0, hUsj]⟩
    have hle_min : Subset.card (unionFin Us) ≤ Subset.card (unionFin Us') := hmin i Us' hval'
    have hunion' : unionFin Us' = Subset.union (Uminus i) (Subset.union T1.1 T2.1) := by
      apply Subset.ext; intro x
      apply Bool.eq_iff_iff.mpr
      rw [mem_unionFin]
      simp only [Subset.union, Bool.or_eq_true, Uminus, List.any_eq_true]
      constructor
      · intro ⟨j, hj⟩
        dsimp only [Us'] at hj
        by_cases hji : j = i
        · subst hji; simp [Subset.empty] at hj
        · by_cases hj0 : j = col0
          · subst hj0; simp only [hji, ↓reduceIte, Subset.union, Bool.or_eq_true] at hj; exact Or.inr hj
          · simp [hji, hj0] at hj
            exact Or.inl ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hji]⟩, hj⟩
      · intro h
        cases h with
        | inl hL =>
          obtain ⟨j, hjf, hjx⟩ := hL
          have hji : j ≠ i := by have := (List.mem_filter.mp hjf).2; simp at this; exact this
          have hj0 : j ≠ col0 := fun heq => by subst heq; rw [hval.2] at hjx; simp [Subset.empty] at hjx
          exact ⟨j, by simp [Us', hji, hj0, hjx]⟩
        | inr hR =>
          refine ⟨col0, ?_⟩
          dsimp only [Us']
          have h0i : col0 ≠ i := hi_ne.symm
          simp only [h0i, ↓reduceIte, Subset.union, Bool.or_eq_true]
          exact hR
    rw [hunion'] at hle_min
    have h1 := Subset.card_union_add_card_inter (Uminus i) (Subset.union T1.1 T2.1)
    have h2 := Subset.card_union_add_card_inter T1.1 T2.1
    rw [T1.2, T2.2] at h2
    have hcomm : Subset.inter (Uminus i) (Subset.union T1.1 T2.1) =
        Subset.inter (Subset.union T1.1 T2.1) (Uminus i) := by
      apply Subset.ext; intro x; exact Bool.and_comm _ _
    rw [hcomm] at h1
    have hUi_le : Subset.card (Uminus i) ≤ Subset.card (unionFin Us) := Subset.card_le_of_sub (hsub_Ui i)
    omega
  -- Sum hswap_i over P
  have hsum_swap :
      (P.map (fun _ => Subset.card (Subset.inter T1.1 T2.1))).sum +
      (P.map (fun i => Subset.card (Subset.inter (Subset.union T1.1 T2.1) (Uminus i)))).sum +
      (P.map (fun i => Subset.card (unionFin Us) - Subset.card (Uminus i))).sum ≤
      (P.map (fun _ => 2 * k)).sum := by
    have hgen : ∀ (l : List (Fin q)) (f g h r : Fin q -> Nat),
        (∀ i ∈ l, f i + g i + h i ≤ r i) ->
        (l.map f).sum + (l.map g).sum + (l.map h).sum ≤ (l.map r).sum := by
      intro l f g h r; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall; simp only [List.map_cons, List.sum_cons]
        have := hall a List.mem_cons_self; have := ih (fun i hi => hall i (List.mem_cons_of_mem a hi)); omega
    exact hgen P _ _ _ _ hswap_i
  rw [sum_const_eq_mul, sum_const_eq_mul, hP_len] at hsum_swap
  let mult (x : Fin n) : Nat := P.countP (fun j => Us j x)
  have hU_iff_mult : ∀ x : Fin n, unionFin Us x = true ↔ 1 ≤ mult x := by
    intro x; dsimp only [mult]; rw [mem_unionFin]
    constructor
    · intro ⟨j, hj⟩
      have hj0 : j ≠ col0 := fun heq => by subst heq; rw [hval.2] at hj; simp [Subset.empty] at hj
      have hjP : j ∈ P := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj0]⟩
      have hpos : 0 < P.countP (fun j' => Us j' x) := by
        rw [← Subset.length_filter_eq_countP]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hjP, hj⟩)
      omega
    · intro hpos
      obtain ⟨j, _, hj⟩ := Subset.exists_mem_of_countP_pos P (fun j => Us j x) (by omega)
      exact ⟨j, hj⟩
  have hcount_Uminus : ∀ x : Fin n, unionFin Us x = true ->
      q - 2 ≤ P.countP (fun i => Uminus i x) := by
    intro x hxU
    have hm1 : 1 ≤ P.countP (fun j => Us j x) := (hU_iff_mult x).mp hxU
    obtain ⟨j1, hj1P, hj1x⟩ := Subset.exists_mem_of_countP_pos P (fun j => Us j x) (by omega)
    have hsub : ∀ i ∈ P.filter (fun i => decide (i ≠ j1)),
        i ∈ P.filter (fun i => Uminus i x) := by
      intro i hi
      have hiP := (List.mem_filter.mp hi).1
      have hij1 : i ≠ j1 := by have := (List.mem_filter.mp hi).2; simp at this; exact this
      refine List.mem_filter.mpr ⟨hiP, ?_⟩
      dsimp only [Uminus]; rw [List.any_eq_true]
      exact ⟨j1, List.mem_filter.mpr ⟨List.mem_finRange j1, by simp [hij1.symm]⟩, hj1x⟩
    have hnd1 : (P.filter (fun i => decide (i ≠ j1))).Nodup := ((List.nodup_finRange q).filter _).filter _
    have hle := Subset.nodup_length_le_of_subset _ _ hnd1 hsub
    have hdrop := length_filter_ne_of_mem P j1 ((List.nodup_finRange q).filter _) hj1P
    rw [Subset.length_filter_eq_countP] at hle hdrop
    have hlen_u := Subset.length_filter_eq_countP (fun i => Uminus i x) P
    rw [hP_len] at hdrop
    omega
  have hmid_ge : (q - 2) * Subset.card (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us)) ≤
      (P.map (fun i => Subset.card (Subset.inter (Subset.union T1.1 T2.1) (Uminus i)))).sum := by
    have h1 := fubini_countP P (List.finRange n) (fun i x => Subset.union T1.1 T2.1 x && Uminus i x)
    change _ ≤ (P.map (fun i => (List.finRange n).countP (fun x => Subset.union T1.1 T2.1 x && Uminus i x))).sum
    rw [h1]
    have hrhs_gen : ∀ (xs : List (Fin n)) (p : Fin n -> Bool) (c0 : Nat),
        c0 * xs.countP p = (xs.map (fun x => if p x then c0 else 0)).sum := by
      intro xs p c0
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons]
        cases p a <;> simp [Nat.mul_add] <;> omega
    have hrhs : (q - 2) * Subset.card (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us)) =
        ((List.finRange n).map (fun x => if Subset.inter (Subset.union T1.1 T2.1) (unionFin Us) x then q - 2 else 0)).sum :=
      hrhs_gen (List.finRange n) (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us)) (q - 2)
    rw [hrhs]
    refine list_map_sum_le (List.finRange n) _ _ (fun x _ => ?_)
    cases hI : Subset.inter (Subset.union T1.1 T2.1) (unionFin Us) x
    · simp
    · simp only [Subset.inter, Bool.and_eq_true] at hI
      simp only [↓reduceIte, hI.1, Bool.true_and]
      exact hcount_Uminus x hI.2
  have hthird_fub : (P.map (fun i => Subset.card (unionFin Us) - Subset.card (Uminus i))).sum =
      ((List.finRange n).map (fun x => P.countP (fun i => unionFin Us x && !Uminus i x))).sum := by
    have h1 : P.map (fun i => Subset.card (unionFin Us) - Subset.card (Uminus i)) =
        P.map (fun i => (List.finRange n).countP (fun x => unionFin Us x && !Uminus i x)) := by
      apply List.map_congr_left; intro i _
      exact (card_sdiff_of_sub (hsub_Ui i)).symm
    rw [h1]
    exact fubini_countP P (List.finRange n) (fun i x => unionFin Us x && !Uminus i x)
  have hmult_sum : ((List.finRange n).map mult).sum ≤ 2 * k * (q - 1) := by
    have h1 := fubini_countP P (List.finRange n) (fun j x => Us j x)
    have heq : ((List.finRange n).map mult).sum = (P.map (fun j => Subset.card (Us j))).sum := h1.symm
    rw [heq]
    have hle := list_map_sum_le P (fun j => Subset.card (Us j)) (fun _ => 2 * k) (fun j hj => by
      have hj0 : j ≠ col0 := by have := (List.mem_filter.mp hj).2; simp at this; exact this
      obtain ⟨A, B, _, _, _, hUsj⟩ := hval.1 j hj0
      rw [hUsj]; have := Subset.card_union_le A.1 B.1; rw [A.2, B.2] at this; omega)
    rw [sum_const_eq_mul, hP_len, Nat.mul_comm] at hle
    exact hle
  have hpt_two : ∀ x : Fin n,
      (if unionFin Us x = true then 2 else 0) ≤
        mult x + P.countP (fun i => unionFin Us x && !Uminus i x) := by
    intro x
    cases hxU : unionFin Us x
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      have hm1 := (hU_iff_mult x).mp hxU
      by_cases hm2 : 2 ≤ mult x
      · omega
      · have hm_eq1 : P.countP (fun j => Us j x) = 1 := by change mult x = 1; omega
        obtain ⟨j1, hj1P, hj1x⟩ := Subset.exists_mem_of_countP_pos P (fun j => Us j x) (by omega)
        have hUm_false : Uminus j1 x = false := by
          cases hUm : Uminus j1 x
          · rfl
          · dsimp only [Uminus] at hUm; rw [List.any_eq_true] at hUm
            obtain ⟨j2, hj2f, hj2x⟩ := hUm
            have hj2_ne : j2 ≠ j1 := by have := (List.mem_filter.mp hj2f).2; simp at this; exact this
            have hj2_ne0 : j2 ≠ col0 := fun heq => by subst heq; rw [hval.2] at hj2x; simp [Subset.empty] at hj2x
            have hj2P : j2 ∈ P := List.mem_filter.mpr ⟨List.mem_finRange j2, by simp [hj2_ne0]⟩
            have h1 := (countP_eq_one_iff P (fun j => Us j x) ((List.nodup_finRange q).filter _)).mp hm_eq1
            obtain ⟨_, _, _, huniq⟩ := h1
            exact absurd ((huniq j2 hj2P hj2x).trans (huniq j1 hj1P hj1x).symm) hj2_ne
        have hpos_not : 0 < P.countP (fun i => !Uminus i x) := by
          rw [← Subset.length_filter_eq_countP]
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hj1P, by simp [hUm_false]⟩)
        omega
  have htwoU_le : 2 * Subset.card (unionFin Us) ≤
      ((List.finRange n).map mult).sum +
      ((List.finRange n).map (fun x => P.countP (fun i => unionFin Us x && !Uminus i x))).sum := by
    have hrhs_gen2 : ∀ (xs : List (Fin n)) (p : Fin n -> Bool),
        2 * xs.countP p = (xs.map (fun x => if p x then 2 else 0)).sum := by
      intro xs p
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons]
        cases p a <;> simp <;> omega
    rw [show 2 * Subset.card (unionFin Us) = _ from hrhs_gen2 (List.finRange n) (unionFin Us)]
    have hgen : ∀ (l : List (Fin n)) (a b c : Fin n -> Nat),
        (∀ x ∈ l, a x ≤ b x + c x) -> (l.map a).sum ≤ (l.map b).sum + (l.map c).sum := by
      intro l a b c; induction l with
      | nil => intro _; simp
      | cons x tl ih =>
        intro h; simp only [List.map_cons, List.sum_cons]
        have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem x hy)); omega
    exact hgen (List.finRange n) _ _ _ (fun x _ => hpt_two x)
  rw [← hthird_fub] at htwoU_le
  have hU_le_2kq := card_unionFin_validProt_le hval
  have hmul_comm : (q - 1) * (2 * k) = 2 * k * (q - 1) := Nat.mul_comm _ _
  rw [hmul_comm] at hsum_swap
  omega

/-- Express `2k - |tau(T1) ∪ tau(T2)|` as `|T1 ∩ T2| + |(T1 ∪ T2) ∩ U|`. -/
theorem trace_union_loss_eq {n k : Nat} (U : Subset n) (T1 T2 : KVertex n k) :
    Subset.card (Subset.union (traceOn (Subset.compl U) T1.1) (traceOn (Subset.compl U) T2.1)) +
      Subset.card (Subset.inter T1.1 T2.1) +
      Subset.card (Subset.inter (Subset.union T1.1 T2.1) U) = 2 * k := by
  have heq : Subset.union (traceOn (Subset.compl U) T1.1) (traceOn (Subset.compl U) T2.1) =
      Subset.sdiff (Subset.union T1.1 T2.1) U := by
    apply Subset.ext; intro i
    simp only [traceOn, Subset.union, Subset.inter, Subset.sdiff, Subset.compl]
    cases T1.1 i <;> cases T2.1 i <;> cases U i <;> rfl
  rw [heq]
  have h1 := Subset.card_sdiff_add_card_inter (Subset.union T1.1 T2.1) U
  have h2 := Subset.card_union_add_card_inter T1.1 T2.1
  rw [T1.2, T2.2] at h2
  omega

/-- `Δ = 0` is impossible for any `3 ≤ q ≤ k` and `(2 * q - 1) * k ≤ n`. -/
theorem delta_pos_of_min_prot {n k q : Nat} {c : KVertex n k -> Nat}
    (hc : IsPartialCFON n k q c) (hq : 3 ≤ q) (hqk : q ≤ k)
    (hn : (2 * q - 1) * k ≤ n)
    {col0 : Fin q} {Us : Fin q -> Subset n}
    (hval : ValidProtChoice c col0 Us)
    (hmin : ∀ (col0' : Fin q) (Us' : Fin q -> Subset n),
      ValidProtChoice c col0' Us' ->
      Subset.card (unionFin Us) ≤ Subset.card (unionFin Us')) :
    Subset.card (unionFin Us) < 2 * k * (q - 1) := by
  have hge2 := padding_every_class_ge_two hc (by omega) hqk hn
  have hU_le := card_unionFin_validProt_le hval
  by_cases hlt : Subset.card (unionFin Us) < 2 * k * (q - 1)
  · exact hlt
  · exfalso
    have hU_eq : Subset.card (unionFin Us) = 2 * k * (q - 1) := by omega
    let C0 := (allKVertices n k).filter (fun T => decide (c T = col0.val + 1))
    have hC0_ge2 : 2 ≤ C0.length := hge2 (col0.val + 1) (by omega) (by have := col0.isLt; omega)
    have hC0_nd : C0.Nodup := (nodup_allKVertices n k).filter _
    obtain ⟨T1, T2, hT1, hT2, hne⟩ := list_extract_two hC0_nd hC0_ge2
    have hc1 : c T1 = col0.val + 1 := by have := (List.mem_filter.mp hT1).2; simp at this; exact this
    have hc2 : c T2 = col0.val + 1 := by have := (List.mem_filter.mp hT2).2; simp at this; exact this
    have hsl := swap_loss_inequality hq hval hmin hne hc1 hc2
    rw [hU_eq] at hsl
    have hloss := trace_union_loss_eq (unionFin Us) T1 T2
    have htr_le : Subset.card (Subset.union (traceOn (Subset.compl (unionFin Us)) T1.1)
        (traceOn (Subset.compl (unionFin Us)) T2.1)) ≤ Subset.card (Subset.compl (unionFin Us)) :=
      Subset.card_le_of_sub (fun i hi => by
        simp only [Subset.union, Bool.or_eq_true] at hi
        cases hi with
        | inl h => exact traceOn_sub_M _ _ i h
        | inr h => exact traceOn_sub_M _ _ i h)
    have hzero_mul : ∀ a b : Nat, 1 ≤ a -> a * b = 0 -> b = 0 := by
      intro a b ha h0
      cases b with
      | zero => rfl
      | succ b' =>
        have h1 : 1 * 1 ≤ a * (b' + 1) := Nat.mul_le_mul ha (by omega)
        omega
    have hM_ge_2k : 2 * k ≤ Subset.card (Subset.compl (unionFin Us)) := by
      have hz1 : Subset.card (Subset.inter T1.1 T2.1) = 0 := hzero_mul (q - 1) _ (by omega) (by omega)
      have hz2 : Subset.card (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us)) = 0 :=
        hzero_mul (q - 2) _ (by omega) (by omega)
      omega
    have hsys := exactTraceSystem_of_protected hc (col0.val + 1) (unionFin Us) (by omega)
      (fun col h1 h2 hne_c => by
        let j : Fin q := ⟨col - 1, by omega⟩
        have hj_val : j.val + 1 = col := by simp [j]; omega
        have hj_ne : j ≠ col0 := fun heq => hne_c (by rw [← hj_val, heq])
        obtain ⟨A, B, hAB, hcA, hcB, hUsj⟩ := hval.1 j hj_ne
        rw [hj_val] at hcA hcB
        exact ⟨A, B, hAB, hcA, hcB,
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi]),
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi])⟩)
    by_cases hm2k1 : 2 * k + 1 ≤ Subset.card (Subset.compl (unionFin Us))
    · exact trace_impossible_ge_2k_add_1 (by omega) hm2k1 hC0_ge2 hsys
    · obtain ⟨A, hAC, B, hBC, hAB, hAB_le⟩ :=
        adjacent_s_set_trace_union hsys (by omega) (by omega) hC0_ge2
      have hcA : c A = col0.val + 1 := by have := (List.mem_filter.mp hAC).2; simp at this; exact this
      have hcB : c B = col0.val + 1 := by have := (List.mem_filter.mp hBC).2; simp at this; exact this
      have hsl2 := swap_loss_inequality hq hval hmin hAB hcA hcB
      rw [hU_eq] at hsl2
      have hloss2 := trace_union_loss_eq (unionFin Us) A B
      have hz1 : Subset.card (Subset.inter A.1 B.1) = 0 := hzero_mul (q - 1) _ (by omega) (by omega)
      have hz2 : Subset.card (Subset.inter (Subset.union A.1 B.1) (unionFin Us)) = 0 :=
        hzero_mul (q - 2) _ (by omega) (by omega)
      omega

/-- **General Swap-Loss Partial Lower Bound Theorem:**
For ALL `3 ≤ q ≤ k` and ALL `n ≥ (2 * q - 1) * k` satisfying
`2 * (2 * q * k - n) < (k - 1) * (q - 2)`: `P(n, k) ≥ q + 1`! -/
theorem partial_lower_swap_loss_general {n k q : Nat}
    (hq : 3 ≤ q) (hqk : q ≤ k) (hn : (2 * q - 1) * k ≤ n)
    (hgap : 2 * (2 * q * k - n) < (k - 1) * (q - 2)) :
    ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k q c := by
  by_cases hn_big : 2 * q * k + 1 ≤ n
  · exact partial_lower_2qk_add_1 (by omega) (by omega) hqk hn_big
  · intro ⟨c, hc⟩
    have hge2 := padding_every_class_ge_two hc (by omega) hqk hn
    obtain ⟨col0, Us, hval, hmin⟩ := exists_min_prot_choice hge2 (by omega)
    have hU_lt : Subset.card (unionFin Us) < 2 * k * (q - 1) :=
      delta_pos_of_min_prot hc hq hqk hn hval hmin
    have hM_ge : k + 1 ≤ Subset.card (Subset.compl (unionFin Us)) := by
      rw [card_compl_eq]
      have h2q := mul_two_pred_add_k k q (by omega)
      omega
    let C0 := (allKVertices n k).filter (fun T => decide (c T = col0.val + 1))
    have hC0_ge2 : 2 ≤ C0.length := hge2 (col0.val + 1) (by omega) (by have := col0.isLt; omega)
    have hsys := exactTraceSystem_of_protected hc (col0.val + 1) (unionFin Us) (by omega)
      (fun col h1 h2 hne_c => by
        let j : Fin q := ⟨col - 1, by omega⟩
        have hj_val : j.val + 1 = col := by simp [j]; omega
        have hj_ne : j ≠ col0 := fun heq => hne_c (by rw [← hj_val, heq])
        obtain ⟨A, B, hAB, hcA, hcB, hUsj⟩ := hval.1 j hj_ne
        rw [hj_val] at hcA hcB
        exact ⟨A, B, hAB, hcA, hcB,
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi]),
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi])⟩)
    have hM_le : Subset.card (Subset.compl (unionFin Us)) ≤ 2 * k := by
      by_cases h : 2 * k + 1 ≤ Subset.card (Subset.compl (unionFin Us))
      · exact absurd hsys (trace_impossible_ge_2k_add_1 (by omega) h hC0_ge2)
      · omega
    have hΔ_le : 2 * k * (q - 1) - Subset.card (unionFin Us) ≤ 2 * q * k - n := by
      have hcomp := card_compl_eq (unionFin Us)
      have hmul := mul_two_pred k q (by omega)
      omega
    obtain ⟨T1, hT1, T2, hT2, hne, htr_le⟩ :=
      adjacent_s_set_trace_union hsys (by omega) hM_ge hC0_ge2
    have hc1 : c T1 = col0.val + 1 := by have := (List.mem_filter.mp hT1).2; simp at this; exact this
    have hc2 : c T2 = col0.val + 1 := by have := (List.mem_filter.mp hT2).2; simp at this; exact this
    have hsl := swap_loss_inequality hq hval hmin hne hc1 hc2
    have hloss := trace_union_loss_eq (unionFin Us) T1 T2
    have hsum_loss : k - 1 ≤ Subset.card (Subset.inter T1.1 T2.1) +
        Subset.card (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us)) := by omega
    have hmul_lb : (k - 1) * (q - 2) ≤
        (q - 1) * Subset.card (Subset.inter T1.1 T2.1) +
        (q - 2) * Subset.card (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us)) := by
      have h1 : (q - 2) * (k - 1) ≤ (q - 2) * (Subset.card (Subset.inter T1.1 T2.1) +
          Subset.card (Subset.inter (Subset.union T1.1 T2.1) (unionFin Us))) :=
        Nat.mul_le_mul_left (q - 2) hsum_loss
      rw [Nat.mul_add] at h1
      have h2 : (q - 2) * Subset.card (Subset.inter T1.1 T2.1) ≤
          (q - 1) * Subset.card (Subset.inter T1.1 T2.1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm (k - 1) (q - 2)]
      omega
    omega

/-- **Padding-Barrier Threshold (General `k ≥ 5`, Partial):**
For EVERY `k ≥ 5` and EVERY `n ≥ 2 * k^2 - k`: `P(n, k) = k + 1`. -/
theorem partial_lower_padding_barrier_k_ge_5 {n k : Nat} (hk : 5 ≤ k) (hn : 2 * k * k - k ≤ n) :
    ¬ ∃ c : KVertex n k -> Nat, IsPartialCFON n k k c := by
  have hpad : (2 * k - 1) * k ≤ n := by
    have : (2 * k - 1) * k = 2 * k * k - k := by rw [Nat.sub_mul, Nat.one_mul]
    rw [this]; exact hn
  refine partial_lower_swap_loss_general (by omega) (Nat.le_refl k) hpad ?_
  have hdiff : 2 * k * k - n ≤ k := by omega
  have hmul : 2 * k < (k - 1) * (k - 2) := by
    have h1 : 3 * (k - 1) ≤ (k - 2) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
    rw [Nat.mul_comm (k - 2) (k - 1)] at h1
    omega
  omega

/-- **Padding-Barrier Threshold (General `k ≥ 5`, Full):**
For EVERY `k ≥ 5` and EVERY `n ≥ 2 * k^2 - k`: `F(n, k) = k + 2`. -/
theorem full_lower_padding_barrier_k_ge_5 {n k : Nat} (hk : 5 ≤ k) (hn : 2 * k * k - k ≤ n) :
    ¬ ∃ c : KVertex n k -> Nat, IsFullCFON n k (k + 1) c := by
  have htr : k * k + k + 2 ≤ n := by
    have h1 : 2 * k + 2 ≤ k * k := by
      have : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk
      omega
    have h2 : 2 * k * k = k * k + k * k := by rw [Nat.two_mul, Nat.add_mul]
    omega
  exact partial_to_full_transfer_general (by omega) htr (partial_lower_padding_barrier_k_ge_5 hk hn)

/-! ## Section 7: `K(n, 4)` Thresholds (`n ≥ 28` for `P = 5, F = 6`; `n ≥ 22` for `P ≥ 4, F ≥ 5`) -/

/-- Double-counting lemma: in an `8`-element set `M`, any exact trace system for `k = 4`
whose original 4-sets satisfy `|T1 ∩ T2| ≤ 2` is IMPOSSIBLE (`max(54, 59) = 59 < 70 = choose 8 4`)! -/
theorem m8_k4_trace_impossible_of_inter_le_2 {n : Nat} {M : Subset n} {C : List (KVertex n 4)}
    (hM8 : Subset.card M = 8) (hC2 : 2 ≤ C.length)
    (hinter : ∀ T1 ∈ C, ∀ T2 ∈ C, T1 ≠ T2 -> Subset.card (Subset.inter T1.1 T2.1) ≤ 2) :
    ¬ ExactTraceSystem n 4 M C := by
  intro hsys
  have hno0 : ∀ T ∈ C, 1 ≤ Subset.card (traceOn M T.1) := by
    intro T hT
    obtain ⟨T', hT'C, hne⟩ := list_extract_other hsys.nodup hC2 T
    have hub := trace_union_bound hsys (by omega) hT hT'C hne
    have hule := Subset.card_union_le (traceOn M T.1) (traceOn M T'.1)
    have hle4 : Subset.card (traceOn M T'.1) ≤ 4 := by
      have := traceOn_card_le M T'.1; rw [T'.2] at this; exact this
    omega
  have hno1 : ∀ T ∈ C, Subset.card (traceOn M T.1) ≠ 1 := by
    intro T1 hT1 hcard1
    obtain ⟨a, ha⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (traceOn M T1.1))
    have haM : M a = true := traceOn_sub_M M T1.1 a ha
    have hM7_card : Subset.card (Subset.erase a M) = 7 := by
      have := Subset.card_erase_of_mem haM; omega
    obtain ⟨G, hGM7, hGcard⟩ := Subset.exists_sub_of_card_le (Subset.erase a M) 3 (by omega)
    have hsd_card : 2 ≤ Subset.card (Subset.sdiff (Subset.erase a M) G) := by
      rw [card_sdiff_of_sub hGM7]; omega
    obtain ⟨x, hx⟩ := Subset.exists_mem_of_card_pos (by omega : 0 < Subset.card (Subset.sdiff (Subset.erase a M) G))
    simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hx
    have hsd2 : 1 ≤ Subset.card (Subset.erase x (Subset.sdiff (Subset.erase a M) G)) := by
      have := Subset.card_erase_of_mem (x := x) (s := Subset.sdiff (Subset.erase a M) G)
        (by simp [Subset.sdiff, hx.1, hx.2])
      omega
    obtain ⟨y, hy⟩ := Subset.exists_mem_of_card_pos hsd2
    simp only [Subset.erase, Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hy
    let Y1 := Subset.insert x G
    let Y2 := Subset.insert y G
    have hY1M : Subset.Sub Y1 M := by
      intro i hi; simp only [Y1, Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hi
      cases hi with
      | inl h => subst h; have := hx.1; simp only [Subset.erase, Bool.and_eq_true] at this; exact this.2
      | inr h => have := hGM7 i h; simp only [Subset.erase, Bool.and_eq_true] at this; exact this.2
    have hY2M : Subset.Sub Y2 M := by
      intro i hi; simp only [Y2, Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at hi
      cases hi with
      | inl h => subst h; exact hy.2.1.2
      | inr h => have := hGM7 i h; simp only [Subset.erase, Bool.and_eq_true] at this; exact this.2
    have hY1card : Subset.card Y1 = 4 := by
      change Subset.card (Subset.insert x G) = 4
      rw [Subset.card_insert_of_not_mem hx.2, hGcard]
    have hY2card : Subset.card Y2 = 4 := by
      change Subset.card (Subset.insert y G) = 4
      rw [Subset.card_insert_of_not_mem hy.2.2, hGcard]
    obtain ⟨U1, hU1C, hU1Y1, _⟩ := hsys.cover Y1 hY1M (by omega)
    obtain ⟨U2, hU2C, hU2Y2, _⟩ := hsys.cover Y2 hY2M (by omega)
    have hY1_na : Y1 a = false := by
      cases h : Y1 a
      · rfl
      · simp only [Y1, Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at h
        cases h with
        | inl hax => rw [← hax] at hx; simp [Subset.erase] at hx
        | inr haG => have := hGM7 a haG; simp [Subset.erase] at this
    have hY2_na : Y2 a = false := by
      cases h : Y2 a
      · rfl
      · simp only [Y2, Subset.insert, Bool.or_eq_true, decide_eq_true_eq] at h
        cases h with
        | inl hay => rw [← hay] at hy; simp at hy
        | inr haG => have := hGM7 a haG; simp [Subset.erase] at this
    have hU1_ne : U1 ≠ T1 := fun heq => by subst heq; have := hU1Y1 a ha; rw [hY1_na] at this; cases this
    have hU2_ne : U2 ≠ T1 := fun heq => by subst heq; have := hU2Y2 a ha; rw [hY2_na] at this; cases this
    have hU1_c4 : Subset.card (traceOn M U1.1) = 4 := by
      have hub := trace_union_bound hsys (by omega) hT1 hU1C hU1_ne.symm
      have hule := Subset.card_union_le (traceOn M T1.1) (traceOn M U1.1)
      have hle4 : Subset.card (traceOn M U1.1) ≤ 4 := by
        have := traceOn_card_le M U1.1; rw [U1.2] at this; exact this
      omega
    have hU2_c4 : Subset.card (traceOn M U2.1) = 4 := by
      have hub := trace_union_bound hsys (by omega) hT1 hU2C hU2_ne.symm
      have hule := Subset.card_union_le (traceOn M T1.1) (traceOn M U2.1)
      have hle4 : Subset.card (traceOn M U2.1) ≤ 4 := by
        have := traceOn_card_le M U2.1; rw [U2.2] at this; exact this
      omega
    have hU1_eq : U1.1 = Y1 := by
      have h1 : traceOn M U1.1 = Y1 := Subset.eq_of_sub_of_card_le hU1Y1 (by omega)
      have h2 : traceOn M U1.1 = U1.1 :=
        Subset.eq_of_sub_of_card_le (fun i hi => by simp [traceOn, Subset.inter] at hi; exact hi.1)
          (by rw [U1.2, hU1_c4]; exact Nat.le_refl 4)
      exact h2.symm.trans h1
    have hU2_eq : U2.1 = Y2 := by
      have h1 : traceOn M U2.1 = Y2 := Subset.eq_of_sub_of_card_le hU2Y2 (by omega)
      have h2 : traceOn M U2.1 = U2.1 :=
        Subset.eq_of_sub_of_card_le (fun i hi => by simp [traceOn, Subset.inter] at hi; exact hi.1)
          (by rw [U2.2, hU2_c4]; exact Nat.le_refl 4)
      exact h2.symm.trans h1
    have hU12_ne : U1 ≠ U2 := by
      intro heq
      have hYeq : Y1 = Y2 := hU1_eq.symm.trans ((congrArg Subtype.val heq).trans hU2_eq)
      have hval := congrArg (fun f => f x) hYeq
      simp [Y1, Y2, Subset.insert, Ne.symm hy.1, hx.2] at hval
    have hGsub : Subset.Sub G (Subset.inter U1.1 U2.1) := by
      intro i hiG; rw [hU1_eq, hU2_eq]; simp [Subset.inter, Y1, Y2, Subset.insert, hiG]
    have h3le := Subset.card_le_of_sub hGsub
    have hle2 := hinter U1 hU1C U2 hU2C hU12_ne
    omega
  let C2 := C.filter (fun T => decide (Subset.card (traceOn M T.1) = 2))
  let C3 := C.filter (fun T => decide (Subset.card (traceOn M T.1) = 3))
  let C4 := C.filter (fun T => decide (Subset.card (traceOn M T.1) = 4))
  have hC2_le1 : C2.length ≤ 1 := by
    by_cases h : C2.length ≤ 1
    · exact h
    · exfalso
      have hC2_nd : C2.Nodup := hsys.nodup.filter _
      obtain ⟨A, B, hA, hB, hAB⟩ := list_extract_two hC2_nd (by omega)
      have hAC := (List.mem_filter.mp hA).1
      have hBC := (List.mem_filter.mp hB).1
      have hAc : Subset.card (traceOn M A.1) = 2 := by have := (List.mem_filter.mp hA).2; simp at this; exact this
      have hBc : Subset.card (traceOn M B.1) = 2 := by have := (List.mem_filter.mp hB).2; simp at this; exact this
      have hub := trace_union_bound hsys (by omega) hAC hBC hAB
      have hule := Subset.card_union_le (traceOn M A.1) (traceOn M B.1)
      omega
  -- Packing bound via fubini_countP
  have hpacking : ∀ (l : List (KVertex n 4)) (r t : Nat) (B : Subset n),
      l.Nodup ->
      (∀ T ∈ l, Subset.Sub (traceOn M T.1) B ∧ Subset.card (traceOn M T.1) = r) ->
      (∀ T1 ∈ l, ∀ T2 ∈ l, T1 ≠ T2 -> Subset.card (Subset.inter (traceOn M T1.1) (traceOn M T2.1)) < t) ->
      l.length * choose r t ≤ choose (Subset.card B) t := by
    intro l r t B hnd hsz hdisj
    let Ts := Subset.kSubsetsOf B t
    have hTs_len : Ts.length = choose (Subset.card B) t := Subset.length_kSubsetsOf B t
    have hfub := fubini_countP l Ts (fun T S => decide (Subset.Sub S (traceOn M T.1)))
    have hLHS : (l.map (fun T => Ts.countP (fun S => decide (Subset.Sub S (traceOn M T.1))))).sum =
        l.length * choose r t := by
      have hmap : l.map (fun T => Ts.countP (fun S => decide (Subset.Sub S (traceOn M T.1)))) =
          l.map (fun _ => choose r t) := by
        apply List.map_congr_left; intro T hT
        have ⟨hTB, hTc⟩ := hsz T hT
        have hlen_subT : (Subset.kSubsetsOf (traceOn M T.1) t).length = choose r t := by
          rw [Subset.length_kSubsetsOf, hTc]
        rw [← Subset.length_filter_eq_countP]
        have h12 : (Ts.filter (fun S => decide (Subset.Sub S (traceOn M T.1)))).length ≤
            (Subset.kSubsetsOf (traceOn M T.1) t).length :=
          Subset.nodup_length_le_of_subset _ _ ((Subset.nodup_kSubsetsOf B t).filter _) (fun S hS => by
            have ⟨h1, h2⟩ := List.mem_filter.mp hS
            have hSc := ((Subset.mem_kSubsetsOf B t S).mp h1).2
            simp only [decide_eq_true_eq] at h2
            exact (Subset.mem_kSubsetsOf _ t S).mpr ⟨h2, hSc⟩)
        have h21 : (Subset.kSubsetsOf (traceOn M T.1) t).length ≤
            (Ts.filter (fun S => decide (Subset.Sub S (traceOn M T.1)))).length :=
          Subset.nodup_length_le_of_subset _ _ (Subset.nodup_kSubsetsOf _ t) (fun S hS => by
            have ⟨hST, hSc⟩ := (Subset.mem_kSubsetsOf _ t S).mp hS
            exact List.mem_filter.mpr ⟨(Subset.mem_kSubsetsOf B t S).mpr ⟨Subset.sub_trans hST hTB, hSc⟩, by simp [hST]⟩)
        omega
      rw [hmap, sum_const_eq_mul]
    have hRHS : (Ts.map (fun S => l.countP (fun T => decide (Subset.Sub S (traceOn M T.1))))).sum ≤ Ts.length := by
      have h1 := list_map_sum_le Ts (fun S => l.countP (fun T => decide (Subset.Sub S (traceOn M T.1))))
        (fun _ => 1) (fun S hS => by
          have hSc := ((Subset.mem_kSubsetsOf B t S).mp hS).2
          rw [← Subset.length_filter_eq_countP]
          by_cases hle1 : (l.filter (fun T => decide (Subset.Sub S (traceOn M T.1)))).length ≤ 1
          · exact hle1
          · exfalso
            have hndf : (l.filter (fun T => decide (Subset.Sub S (traceOn M T.1)))).Nodup := hnd.filter _
            obtain ⟨A, A2, hA, hA2, hne⟩ := list_extract_two hndf (by omega)
            have hAl := (List.mem_filter.mp hA).1
            have hA2l := (List.mem_filter.mp hA2).1
            have hSA : Subset.Sub S (traceOn M A.1) := by have := (List.mem_filter.mp hA).2; simp at this; exact this
            have hSA2 : Subset.Sub S (traceOn M A2.1) := by have := (List.mem_filter.mp hA2).2; simp at this; exact this
            have hSinter : Subset.Sub S (Subset.inter (traceOn M A.1) (traceOn M A2.1)) :=
              fun i hi => by simp [Subset.inter, hSA i hi, hSA2 i hi]
            have h1 := Subset.card_le_of_sub hSinter
            have h2 := hdisj A hAl A2 hA2l hne
            omega)
      rw [sum_const_eq_mul, Nat.mul_one] at h1
      exact h1
    omega
  have hC4_le14 : C4.length ≤ 14 := by
    have hp := hpacking C4 4 3 M (hsys.nodup.filter _)
      (fun T hT => ⟨traceOn_sub_M M T.1, by have := (List.mem_filter.mp hT).2; simp at this; exact this⟩)
      (fun T1 h1 T2 h2 hne => by
        have h1C := (List.mem_filter.mp h1).1; have h2C := (List.mem_filter.mp h2).1
        have hle := Subset.card_le_of_sub (s := Subset.inter (traceOn M T1.1) (traceOn M T2.1))
          (t := Subset.inter T1.1 T2.1) (fun i hi => by
            simp only [traceOn, Subset.inter, Bool.and_eq_true] at hi ⊢; exact ⟨hi.1.1, hi.2.1⟩)
        have hi2 := hinter T1 h1C T2 h2C hne
        omega)
    rw [hM8] at hp
    have h43 : choose 4 3 = 4 := by decide
    have h83 : choose 8 3 = 56 := by decide
    rw [h43, h83] at hp; omega
  have hC3_le9 : C3.length ≤ 9 := by
    have hp := hpacking C3 3 2 M (hsys.nodup.filter _)
      (fun T hT => ⟨traceOn_sub_M M T.1, by have := (List.mem_filter.mp hT).2; simp at this; exact this⟩)
      (fun T1 h1 T2 h2 hne => by
        have h1C := (List.mem_filter.mp h1).1; have h2C := (List.mem_filter.mp h2).1
        have h1c : Subset.card (traceOn M T1.1) = 3 := by have := (List.mem_filter.mp h1).2; simp at this; exact this
        have h2c : Subset.card (traceOn M T2.1) = 3 := by have := (List.mem_filter.mp h2).2; simp at this; exact this
        have hub := trace_union_bound hsys (by omega) h1C h2C hne
        have hu := Subset.card_union_add_card_inter (traceOn M T1.1) (traceOn M T2.1)
        omega)
    rw [hM8] at hp
    have h32 : choose 3 2 = 3 := by decide
    have h82 : choose 8 2 = 28 := by decide
    rw [h32, h82] at hp; omega
  have hC3_le5_of_C2 : 1 ≤ C2.length -> C3.length ≤ 5 := by
    intro hC2pos
    cases hC2l : C2 with
    | nil => rw [hC2l] at hC2pos; simp at hC2pos
    | cons P0 _ =>
      have hP0_C2 : P0 ∈ C2 := by rw [hC2l]; exact List.mem_cons_self
      have hP0C := (List.mem_filter.mp hP0_C2).1
      have hP0c : Subset.card (traceOn M P0.1) = 2 := by have := (List.mem_filter.mp hP0_C2).2; simp at this; exact this
      have hM6_card : Subset.card (Subset.sdiff M (traceOn M P0.1)) = 6 := by
        rw [card_sdiff_of_sub (traceOn_sub_M M P0.1), hM8, hP0c]
      have hp := hpacking C3 3 2 (Subset.sdiff M (traceOn M P0.1)) (hsys.nodup.filter _)
        (fun T hT => by
          have hTC := (List.mem_filter.mp hT).1
          have hTc : Subset.card (traceOn M T.1) = 3 := by have := (List.mem_filter.mp hT).2; simp at this; exact this
          have hne : T ≠ P0 := fun heq => by subst heq; omega
          have hub := trace_union_bound hsys (by omega) hTC hP0C hne
          have hu := Subset.card_union_add_card_inter (traceOn M T.1) (traceOn M P0.1)
          have hdisj0 : Subset.card (Subset.inter (traceOn M T.1) (traceOn M P0.1)) = 0 := by omega
          refine ⟨fun i hi => ?_, hTc⟩
          have hiM := traceOn_sub_M M T.1 i hi
          have hiNot : traceOn M P0.1 i = false := by
            cases hpi : traceOn M P0.1 i
            · rfl
            · have hpos : 0 < Subset.card (Subset.inter (traceOn M T.1) (traceOn M P0.1)) := by
                have h1 : Subset.card (Subset.singleton i) ≤ Subset.card (Subset.inter (traceOn M T.1) (traceOn M P0.1)) :=
                  Subset.card_le_of_sub (fun j hj => by simp [Subset.singleton] at hj; subst hj; simp [Subset.inter, hi, hpi])
                rw [Subset.card_singleton] at h1; omega
              omega
          simp [Subset.sdiff, hiM, hiNot])
        (fun T1 h1 T2 h2 hne => by
          have h1C := (List.mem_filter.mp h1).1; have h2C := (List.mem_filter.mp h2).1
          have h1c : Subset.card (traceOn M T1.1) = 3 := by have := (List.mem_filter.mp h1).2; simp at this; exact this
          have h2c : Subset.card (traceOn M T2.1) = 3 := by have := (List.mem_filter.mp h2).2; simp at this; exact this
          have hub := trace_union_bound hsys (by omega) h1C h2C hne
          have hu := Subset.card_union_add_card_inter (traceOn M T1.1) (traceOn M T2.1)
          omega)
      rw [hM6_card] at hp
      have h32 : choose 3 2 = 3 := by decide
      have h62 : choose 6 2 = 15 := by decide
      rw [h32, h62] at hp; omega
  let Ys := Subset.kSubsetsOf M 4
  have hYs_len : Ys.length = 70 := by rw [Subset.length_kSubsetsOf, hM8]; decide
  have hfub_cov := fubini_countP Ys C (fun Y T => decide (Subset.Sub (traceOn M T.1) Y))
  have hLHS : (Ys.map (fun Y => C.countP (fun T => decide (Subset.Sub (traceOn M T.1) Y)))).sum = 70 := by
    have hmap : Ys.map (fun Y => C.countP (fun T => decide (Subset.Sub (traceOn M T.1) Y))) =
        Ys.map (fun _ => 1) := by
      apply List.map_congr_left; intro Y hY
      have ⟨hYM, hYc⟩ := (Subset.mem_kSubsetsOf M 4 Y).mp hY
      rw [countP_eq_one_iff C _ hsys.nodup]
      obtain ⟨T, hTC, hTY, huniq⟩ := hsys.cover Y hYM (by omega)
      exact ⟨T, hTC, by simp [hTY], fun T' hT'C hT'Y => huniq T' hT'C (by simp at hT'Y; exact hT'Y)⟩
    rw [hmap, sum_const_eq_mul, Nat.mul_one, hYs_len]
  have hcov_T : ∀ T ∈ C,
      Ys.countP (fun Y => decide (Subset.Sub (traceOn M T.1) Y)) =
        choose (8 - Subset.card (traceOn M T.1)) (4 - Subset.card (traceOn M T.1)) := by
    intro T _
    have htM : Subset.Sub (traceOn M T.1) M := traceOn_sub_M M T.1
    have hrem_card : Subset.card (Subset.sdiff M (traceOn M T.1)) = 8 - Subset.card (traceOn M T.1) := by
      rw [card_sdiff_of_sub htM, hM8]
    have hext_len : (Subset.kSubsetsOf (Subset.sdiff M (traceOn M T.1)) (4 - Subset.card (traceOn M T.1))).length =
        choose (8 - Subset.card (traceOn M T.1)) (4 - Subset.card (traceOn M T.1)) := by
      rw [Subset.length_kSubsetsOf, hrem_card]
    rw [← Subset.length_filter_eq_countP]
    have htc_le4 : Subset.card (traceOn M T.1) ≤ 4 := by
      have := traceOn_card_le M T.1; rw [T.2] at this; exact this
    have h12 : (Ys.filter (fun Y => decide (Subset.Sub (traceOn M T.1) Y))).length ≤
        (Subset.kSubsetsOf (Subset.sdiff M (traceOn M T.1)) (4 - Subset.card (traceOn M T.1))).length := by
      refine Subset.length_le_of_inj_on_list _ _ (fun Y => Subset.sdiff Y (traceOn M T.1))
        ((Subset.nodup_kSubsetsOf M 4).filter _) ?_ ?_
      · intro Y hY
        have ⟨hYM4, htY⟩ := List.mem_filter.mp hY
        have ⟨hYM, hYc⟩ := (Subset.mem_kSubsetsOf M 4 Y).mp hYM4
        simp only [decide_eq_true_eq] at htY
        rw [Subset.mem_kSubsetsOf]
        refine ⟨fun i hi => by
          simp only [Subset.sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hi
          simp [Subset.sdiff, hYM i hi.1, hi.2], ?_⟩
        rw [card_sdiff_of_sub htY, hYc]
      · intro Y1 hY1 Y2 hY2 heq
        have htY1 : Subset.Sub (traceOn M T.1) Y1 := by have := (List.mem_filter.mp hY1).2; simp at this; exact this
        have htY2 : Subset.Sub (traceOn M T.1) Y2 := by have := (List.mem_filter.mp hY2).2; simp at this; exact this
        apply Subset.ext; intro i
        cases hti : traceOn M T.1 i
        · have hi := congrArg (fun f => f i) heq; simp [Subset.sdiff, hti] at hi; exact hi
        · rw [htY1 i hti, htY2 i hti]
    have h21 : (Subset.kSubsetsOf (Subset.sdiff M (traceOn M T.1)) (4 - Subset.card (traceOn M T.1))).length ≤
        (Ys.filter (fun Y => decide (Subset.Sub (traceOn M T.1) Y))).length := by
      refine Subset.length_le_of_inj_on_list _ _ (fun D => Subset.union (traceOn M T.1) D)
        (Subset.nodup_kSubsetsOf _ _) ?_ ?_
      · intro D hD
        have ⟨hDrem, hDc⟩ := (Subset.mem_kSubsetsOf _ _ D).mp hD
        have hdisj : Subset.Disj (traceOn M T.1) D := fun i hi => by
          cases hDi : D i
          · rfl
          · have := hDrem i hDi; simp [Subset.sdiff, hi] at this
        refine List.mem_filter.mpr ⟨(Subset.mem_kSubsetsOf M 4 _).mpr ⟨?_, ?_⟩, ?_⟩
        · intro i hi; simp only [Subset.union, Bool.or_eq_true] at hi
          cases hi with
          | inl h => exact htM i h
          | inr h => have := hDrem i h; simp [Subset.sdiff] at this; exact this.1
        · rw [Subset.card_union_of_disj hdisj, hDc]; omega
        · simp only [decide_eq_true_eq]; exact fun i hi => by simp [Subset.union, hi]
      · intro D1 hD1 D2 hD2 heq
        have hD1r := ((Subset.mem_kSubsetsOf _ _ D1).mp hD1).1
        have hD2r := ((Subset.mem_kSubsetsOf _ _ D2).mp hD2).1
        apply Subset.ext; intro i
        cases hti : traceOn M T.1 i
        · have hi := congrArg (fun f => f i) heq; simp [Subset.union, hti] at hi; exact hi
        · cases h1 : D1 i
          · cases h2 : D2 i
            · rfl
            · have := hD2r i h2; simp [Subset.sdiff, hti] at this
          · have := hD1r i h1; simp [Subset.sdiff, hti] at this
    omega
  have hRHS_eq : (C.map (fun T => Ys.countP (fun Y => decide (Subset.Sub (traceOn M T.1) Y)))).sum =
      15 * C2.length + 5 * C3.length + C4.length := by
    have hgen : ∀ (l : List (KVertex n 4)), (∀ T ∈ l, T ∈ C) ->
        (l.map (fun T => Ys.countP (fun Y => decide (Subset.Sub (traceOn M T.1) Y)))).sum =
        15 * (l.filter (fun T => decide (Subset.card (traceOn M T.1) = 2))).length +
        5 * (l.filter (fun T => decide (Subset.card (traceOn M T.1) = 3))).length +
        (l.filter (fun T => decide (Subset.card (traceOn M T.1) = 4))).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hsub
        have haC := hsub a List.mem_cons_self
        have hcov_a := hcov_T a haC
        have ha1 := hno0 a haC
        have ha_ne1 := hno1 a haC
        have ha4 : Subset.card (traceOn M a.1) ≤ 4 := by
          have := traceOn_card_le M a.1; rw [a.2] at this; exact this
        have hih := ih (fun T hT => hsub T (List.mem_cons_of_mem a hT))
        have hcases : Subset.card (traceOn M a.1) = 2 ∨
            Subset.card (traceOn M a.1) = 3 ∨ Subset.card (traceOn M a.1) = 4 := by omega
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hcov_a, hih]
        rcases hcases with h2 | h3 | h4
        · rw [h2]
          have hc62 : choose (8 - 2) (4 - 2) = 15 := by decide
          simp [hc62]; omega
        · rw [h3]
          have hc51 : choose (8 - 3) (4 - 3) = 5 := by decide
          simp [hc51]; omega
        · rw [h4]
          have hc40 : choose (8 - 4) (4 - 4) = 1 := by decide
          simp [hc40]; omega
    exact hgen C (fun _ h => h)
  rw [hLHS, hRHS_eq] at hfub_cov
  by_cases hC2_zero : C2.length = 0
  · omega
  · have hC3_5 := hC3_le5_of_C2 (by omega)
    omega

/-- **`K(n, 4)` Threshold (Partial): `P(n, 4) = 5` for ALL `n ≥ 28`.**
Lowers Algorithmica 2024's `n ≥ 36` to the padding barrier `2k^2 - k = 28` (8-point gain). -/
theorem partial_lower_k4_n28 {n : Nat} (hn : 28 ≤ n) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsPartialCFON n 4 4 c := by
  by_cases hn30 : 30 ≤ n
  · exact partial_lower_swap_loss_general (k := 4) (q := 4) (by omega) (by omega) (by omega) (by omega)
  · intro ⟨c, hc⟩
    have hge2 := padding_every_class_ge_two hc (by omega) (by omega) (by omega)
    obtain ⟨col0, Us, hval, hmin⟩ := exists_min_prot_choice hge2 (by omega)
    have hU_lt : Subset.card (unionFin Us) < 2 * 4 * (4 - 1) :=
      delta_pos_of_min_prot hc (by omega) (by omega) (by omega) hval hmin
    let C0 := (allKVertices n 4).filter (fun T => decide (c T = col0.val + 1))
    have hC0_ge2 : 2 ≤ C0.length := hge2 (col0.val + 1) (by omega) (by have := col0.isLt; omega)
    have hcomp := card_compl_eq (unionFin Us)
    have hsys := exactTraceSystem_of_protected hc (col0.val + 1) (unionFin Us) (by omega)
      (fun col h1 h2 hne_c => by
        let j : Fin 4 := ⟨col - 1, by omega⟩
        have hj_val : j.val + 1 = col := by simp [j]; omega
        have hj_ne : j ≠ col0 := fun heq => hne_c (by rw [← hj_val, heq])
        obtain ⟨A, B, hAB, hcA, hcB, hUsj⟩ := hval.1 j hj_ne
        rw [hj_val] at hcA hcB
        exact ⟨A, B, hAB, hcA, hcB,
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi]),
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi])⟩)
    have hM_le8 : Subset.card (Subset.compl (unionFin Us)) ≤ 8 := by
      by_cases h : 9 ≤ Subset.card (Subset.compl (unionFin Us))
      · exact absurd hsys (trace_impossible_ge_2k_add_1 (k := 4) (by omega) h hC0_ge2)
      · omega
    by_cases hM8 : Subset.card (Subset.compl (unionFin Us)) = 8
    · have hinter2 : ∀ T1 ∈ C0, ∀ T2 ∈ C0, T1 ≠ T2 -> Subset.card (Subset.inter T1.1 T2.1) ≤ 2 := by
        intro T1 h1 T2 h2 hne
        have hc1 : c T1 = col0.val + 1 := by have := (List.mem_filter.mp h1).2; simp at this; exact this
        have hc2 : c T2 = col0.val + 1 := by have := (List.mem_filter.mp h2).2; simp at this; exact this
        have hsl := swap_loss_inequality (k := 4) (q := 4) (by omega) hval hmin hne hc1 hc2
        omega
      exact m8_k4_trace_impossible_of_inter_le_2 hM8 hC0_ge2 hinter2 hsys
    · obtain ⟨T1, hT1, T2, hT2, hne, htr_le⟩ :=
        adjacent_s_set_trace_union hsys (by omega) (by omega) hC0_ge2
      have hc1 : c T1 = col0.val + 1 := by have := (List.mem_filter.mp hT1).2; simp at this; exact this
      have hc2 : c T2 = col0.val + 1 := by have := (List.mem_filter.mp hT2).2; simp at this; exact this
      have hsl := swap_loss_inequality (k := 4) (q := 4) (by omega) hval hmin hne hc1 hc2
      have hloss := trace_union_loss_eq (unionFin Us) T1 T2
      omega

/-- **`K(n, 4)` Threshold (Full): `F(n, 4) = 6` for ALL `n ≥ 28`.**
Lowers the routine quadratic repair `2k^2 + 3k = 44` to `n ≥ 28` (16-point gain; 73 below 2019 Theorem 19's `101`). -/
theorem full_lower_k4_n28 {n : Nat} (hn : 28 ≤ n) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsFullCFON n 4 5 c :=
  transfer_k4_n22 (by omega) (partial_lower_k4_n28 hn)

/-- **`K(n, 4)` Intermediate Lower Bound (Partial): `P(n, 4) ≥ 4` for ALL `n ≥ 22`.** -/
theorem partial_lower_k4_n22 {n : Nat} (hn : 22 ≤ n) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsPartialCFON n 4 3 c := by
  by_cases hn23 : 23 ≤ n
  · exact partial_lower_swap_loss_general (k := 4) (q := 3) (by omega) (by omega) (by omega) (by omega)
  · have hneq : n = 22 := by omega
    intro ⟨c, hc⟩
    have hge2 := padding_every_class_ge_two hc (by omega) (by omega) (by omega)
    obtain ⟨col0, Us, hval, hmin⟩ := exists_min_prot_choice hge2 (by omega)
    have hU_lt : Subset.card (unionFin Us) < 2 * 4 * (3 - 1) :=
      delta_pos_of_min_prot hc (by omega) (by omega) (by omega) hval hmin
    let C0 := (allKVertices n 4).filter (fun T => decide (c T = col0.val + 1))
    have hC0_ge2 : 2 ≤ C0.length := hge2 (col0.val + 1) (by omega) (by have := col0.isLt; omega)
    have hcomp := card_compl_eq (unionFin Us)
    have hsys := exactTraceSystem_of_protected hc (col0.val + 1) (unionFin Us) (by omega)
      (fun col h1 h2 hne_c => by
        let j : Fin 3 := ⟨col - 1, by omega⟩
        have hj_val : j.val + 1 = col := by simp [j]; omega
        have hj_ne : j ≠ col0 := fun heq => hne_c (by rw [← hj_val, heq])
        obtain ⟨A, B, hAB, hcA, hcB, hUsj⟩ := hval.1 j hj_ne
        rw [hj_val] at hcA hcB
        exact ⟨A, B, hAB, hcA, hcB,
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi]),
          fun i hi => sub_unionFin Us j i (by rw [hUsj]; simp [Subset.union, hi])⟩)
    have hM_le8 : Subset.card (Subset.compl (unionFin Us)) ≤ 8 := by
      by_cases h : 9 ≤ Subset.card (Subset.compl (unionFin Us))
      · exact absurd hsys (trace_impossible_ge_2k_add_1 (k := 4) (by omega) h hC0_ge2)
      · omega
    by_cases hM8 : Subset.card (Subset.compl (unionFin Us)) = 8
    · have hinter2 : ∀ T1 ∈ C0, ∀ T2 ∈ C0, T1 ≠ T2 -> Subset.card (Subset.inter T1.1 T2.1) ≤ 2 := by
        intro T1 h1 T2 h2 hne
        have hc1 : c T1 = col0.val + 1 := by have := (List.mem_filter.mp h1).2; simp at this; exact this
        have hc2 : c T2 = col0.val + 1 := by have := (List.mem_filter.mp h2).2; simp at this; exact this
        have hsl := swap_loss_inequality (k := 4) (q := 3) (by omega) hval hmin hne hc1 hc2
        omega
      exact m8_k4_trace_impossible_of_inter_le_2 hM8 hC0_ge2 hinter2 hsys
    · obtain ⟨T1, hT1, T2, hT2, hne, htr_le⟩ :=
        adjacent_s_set_trace_union hsys (by omega) (by omega) hC0_ge2
      have hc1 : c T1 = col0.val + 1 := by have := (List.mem_filter.mp hT1).2; simp at this; exact this
      have hc2 : c T2 = col0.val + 1 := by have := (List.mem_filter.mp hT2).2; simp at this; exact this
      have hsl := swap_loss_inequality (k := 4) (q := 3) (by omega) hval hmin hne hc1 hc2
      have hloss := trace_union_loss_eq (unionFin Us) T1 T2
      omega

/-- **`K(n, 4)` Intermediate Lower Bound (Full): `F(n, 4) ≥ 5` for ALL `n ≥ 22`.** -/
theorem full_lower_k4_n22 {n : Nat} (hn : 22 ≤ n) :
    ¬ ∃ c : KVertex n 4 -> Nat, IsFullCFON n 4 4 c :=
  transfer_k4_q4 (by omega) (partial_lower_k4_n22 hn)

end KneserCFON
