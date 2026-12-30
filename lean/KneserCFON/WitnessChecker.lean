/-
KneserCFON/WitnessChecker.lean
Pure Init-only Lean 4 formalization of:
1. Bitmask representation (`toMask` / `fromMask`) bridging `Nat` bitmasks to `Subset n`.
2. Verified computable checkers `checkSparsePartialCFON` and `checkFullCFON` with
   complete soundness proofs (`sound_checkSparsePartialCFON`, `sound_checkFullCFON`).
3. Kernel-checked `decide` (ZERO `native_decide`!) witness theorems on exact small Kneser graphs:
   - `k63_full_1`: `F(6, 3) = 1`
   - `k84_full_1`: `F(8, 4) = 1`
   - `k73_partial_2` & `k73_full_3`: `P(7, 3) ≤ 2`, `F(7, 3) ≤ 3`
   - `k83_partial_2` & `k83_full_3`: `P(8, 3) ≤ 2`, `F(8, 3) ≤ 3`
Zero Mathlib, zero external dependencies, zero sorry, zero native_decide.
-/

import KneserCFON.Basic

namespace KneserCFON

/-! ## Bitmask encoding of `Subset n` -/

/-- Decode a `Nat` bitmask into `Subset n` via `Nat.testBit`. -/
def fromMask (n : Nat) (m : Nat) : Subset n :=
  fun i => Nat.testBit m i.val

/-- Encode a `Subset n` into a `Nat` bitmask `< 2 ^ n` using bitwise OR. -/
def toMaskAux {n : Nat} (s : Subset n) : Nat -> Nat
  | 0 => 0
  | i + 1 =>
    let rest := toMaskAux s i
    if h : i < n then
      if s ⟨i, h⟩ then rest ||| (2 ^ i) else rest
    else rest

def toMask {n : Nat} (s : Subset n) : Nat := toMaskAux s n

theorem testBit_toMaskAux {n : Nat} (s : Subset n) :
    ∀ (m j : Nat),
      Nat.testBit (toMaskAux s m) j =
        if _ : j < m then
          if hjn : j < n then s ⟨j, hjn⟩ else false
        else false := by
  intro m
  induction m with
  | zero =>
    intro j; simp [toMaskAux]
  | succ m ih =>
    intro j
    unfold toMaskAux
    by_cases hmn : m < n
    · simp only [hmn, ↓reduceDIte]
      cases hsm : s ⟨m, hmn⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih j]
        by_cases hjm : j < m
        · have hjm1 : j < m + 1 := Nat.lt_succ_of_lt hjm
          simp [hjm, hjm1]
        · by_cases hjeq : j = m
          · subst hjeq; simp [hmn, hsm]
          · have hnot : ¬ j < m + 1 := by omega
            simp [hjm, hnot]
      · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, ih j]
        by_cases hjm : j < m
        · have hjm1 : j < m + 1 := Nat.lt_succ_of_lt hjm
          have hne : m ≠ j := by omega
          simp [hjm, hjm1, hne]
        · by_cases hjeq : j = m
          · subst hjeq; simp [hmn, hsm]
          · have hnot : ¬ j < m + 1 := by omega
            have hne : m ≠ j := by omega
            simp [hjm, hnot, hne]
    · simp only [hmn, ↓reduceDIte, ih j]
      by_cases hjm : j < m
      · have hjm1 : j < m + 1 := Nat.lt_succ_of_lt hjm
        simp [hjm, hjm1]
      · by_cases hjeq : j = m
        · subst hjeq; simp [hmn]
        · have hnot : ¬ j < m + 1 := by omega
          simp [hjm, hnot]

theorem testBit_toMask {n : Nat} (s : Subset n) (j : Nat) :
    Nat.testBit (toMask s) j = if h : j < n then s ⟨j, h⟩ else false := by
  unfold toMask
  rw [testBit_toMaskAux]
  by_cases h : j < n <;> simp [h]

theorem fromMask_toMask {n : Nat} (s : Subset n) : fromMask n (toMask s) = s := by
  apply Subset.ext; intro i
  unfold fromMask
  rw [testBit_toMask]
  simp [i.isLt]

theorem toMask_fromMask {n : Nat} {m : Nat} (hm : ∀ j, n ≤ j -> Nat.testBit m j = false) :
    toMask (fromMask n m) = m := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_toMask]
  by_cases h : j < n
  · simp [h, fromMask]
  · simp [h, hm j (by omega)]

theorem disj_iff_land_eq_zero {n : Nat} (s t : Subset n) :
    Subset.Disj s t ↔ (toMask s &&& toMask t == 0) = true := by
  rw [beq_iff_eq]
  constructor
  · intro hdisj
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_toMask, testBit_toMask]
    by_cases h : j < n
    · simp only [h, ↓reduceDIte]
      cases hs : s ⟨j, h⟩
      · rfl
      · simp [hdisj ⟨j, h⟩ hs]
    · simp [h]
  · intro hzero i hi
    have hj := congrArg (fun x => Nat.testBit x i.val) hzero
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_toMask, testBit_toMask] at hj
    simp only [i.isLt, ↓reduceDIte, hi, Bool.true_and] at hj
    exact hj

/-! ## Exact bitmask enumeration of all `k`-subsets of `{0, ..., n - 1}` -/

def maskKSubsets : Nat -> Nat -> List Nat
  | _, 0 => [0]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
      (maskKSubsets n k).map (fun m => m ||| (2 ^ n)) ++ maskKSubsets n (k + 1)

theorem maskKSubsets_high_bits :
    ∀ (n k m : Nat), m ∈ maskKSubsets n k -> ∀ j, n ≤ j -> Nat.testBit m j = false := by
  intro n
  induction n with
  | zero =>
    intro k m hm j _
    cases k with
    | zero => simp [maskKSubsets] at hm; subst hm; simp
    | succ k' => simp [maskKSubsets] at hm
  | succ n ih =>
    intro k m hm j hj
    cases k with
    | zero => simp [maskKSubsets] at hm; subst hm; simp
    | succ k' =>
      simp only [maskKSubsets, List.mem_append, List.mem_map] at hm
      cases hm with
      | inl hL =>
        obtain ⟨m', hm', rfl⟩ := hL
        rw [Nat.testBit_or, Nat.testBit_two_pow, ih k' m' hm' j (by omega)]
        have hne : n ≠ j := by omega
        simp [hne]
      | inr hR =>
        exact ih (k' + 1) m hR j (by omega)

theorem card_fromMask_succ {n m : Nat} :
    Subset.card (fromMask (n + 1) m) =
      Subset.card (fromMask n m) + (if Nat.testBit m n then 1 else 0) := by
  unfold Subset.card fromMask
  rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_singleton]
  rfl

theorem mem_maskKSubsets_iff :
    ∀ (n k m : Nat),
      m ∈ maskKSubsets n k ↔
        (∀ j, n ≤ j -> Nat.testBit m j = false) ∧ Subset.card (fromMask n m) = k := by
  intro n
  induction n with
  | zero =>
    intro k m
    cases k with
    | zero =>
      simp only [maskKSubsets, List.mem_singleton]
      constructor
      · intro hm; subst hm
        exact ⟨fun _ _ => by simp, by simp [Subset.card, List.finRange]⟩
      · intro ⟨hhigh, _⟩
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.zero_testBit]; exact hhigh j (Nat.zero_le j)
    | succ k' =>
      simp only [maskKSubsets, List.not_mem_nil, false_iff]
      intro ⟨_, hcard⟩
      have h0 : Subset.card (fromMask 0 m) = 0 := by simp [Subset.card, List.finRange]
      omega
  | succ n ih =>
    intro k m
    cases k with
    | zero =>
      simp only [maskKSubsets, List.mem_singleton]
      constructor
      · intro hm; subst hm
        refine ⟨fun _ _ => by simp, ?_⟩
        have : fromMask (n + 1) 0 = Subset.empty := by apply Subset.ext; intro i; simp [fromMask, Subset.empty]
        rw [this, Subset.card_empty]
      · intro ⟨hhigh, hcard⟩
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.zero_testBit]
        by_cases hj : j < n + 1
        · cases htb : Nat.testBit m j
          · rfl
          · have h1 : Subset.card (Subset.singleton (⟨j, hj⟩ : Fin (n + 1))) ≤ Subset.card (fromMask (n + 1) m) :=
              Subset.card_le_of_sub (fun i hi => by
                simp [Subset.singleton] at hi; subst hi; exact htb)
            rw [Subset.card_singleton] at h1; omega
        · exact hhigh j (by omega)
    | succ k' =>
      simp only [maskKSubsets, List.mem_append, List.mem_map]
      constructor
      · intro hm
        cases hm with
        | inl hL =>
          obtain ⟨m', hm', rfl⟩ := hL
          have ⟨hhigh', hcard'⟩ := (ih k' m').mp hm'
          refine ⟨?_, ?_⟩
          · intro j hj
            rw [Nat.testBit_or, Nat.testBit_two_pow, hhigh' j (by omega)]
            have hne : n ≠ j := by omega
            simp [hne]
          · rw [card_fromMask_succ]
            have hbitn : Nat.testBit (m' ||| 2 ^ n) n = true := by
              rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
            have hpre : fromMask n (m' ||| 2 ^ n) = fromMask n m' := by
              apply Subset.ext; intro i; unfold fromMask
              rw [Nat.testBit_or, Nat.testBit_two_pow]
              have hne : n ≠ i.val := by have := i.isLt; omega
              simp [hne]
            rw [hbitn, hpre, hcard']; simp
        | inr hR =>
          have ⟨hhigh', hcard'⟩ := (ih (k' + 1) m).mp hR
          refine ⟨fun j hj => hhigh' j (by omega), ?_⟩
          rw [card_fromMask_succ, hhigh' n (Nat.le_refl n), hcard']; simp
      · intro ⟨hhigh, hcard⟩
        rw [card_fromMask_succ] at hcard
        cases hbn : Nat.testBit m n
        · right
          rw [ih (k' + 1) m]
          refine ⟨?_, by simp [hbn] at hcard; exact hcard⟩
          intro j hj
          by_cases hjn : j = n
          · subst hjn; exact hbn
          · exact hhigh j (by omega)
        · left
          let m' := toMask (fromMask n m)
          have hm'_high : ∀ j, n ≤ j -> Nat.testBit m' j = false := by
            intro j hj; dsimp only [m']; rw [testBit_toMask]
            have hlt : ¬ j < n := by omega
            simp [hlt]
          have hm'_card : Subset.card (fromMask n m') = k' := by
            dsimp only [m']; rw [fromMask_toMask]; simp [hbn] at hcard; omega
          refine ⟨m', (ih k' m').mpr ⟨hm'_high, hm'_card⟩, ?_⟩
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_or, Nat.testBit_two_pow]
          dsimp only [m']; rw [testBit_toMask]
          by_cases hjn : j < n
          · have hne : n ≠ j := by omega
            simp [hjn, hne, fromMask]
          · by_cases hjeq : j = n
            · subst hjeq; simp [hbn]
            · have hne : n ≠ j := by omega
              have hge : n + 1 ≤ j := by omega
              simp [hjn, hne, hhigh j hge]

theorem nodup_maskKSubsets : ∀ (n k : Nat), (maskKSubsets n k).Nodup := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [maskKSubsets]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [maskKSubsets]
    | succ k' =>
      simp only [maskKSubsets, List.nodup_append]
      refine ⟨?_, ih (k' + 1), ?_⟩
      · have hnd := ih k'
        have hinj : ∀ a ∈ maskKSubsets n k', ∀ b ∈ maskKSubsets n k',
            (a ||| 2 ^ n) = (b ||| 2 ^ n) -> a = b := by
          intro a ha b hb heq
          apply Nat.eq_of_testBit_eq; intro j
          by_cases hj : j < n
          · have hne : n ≠ j := by omega
            have h := congrArg (fun x => Nat.testBit x j) heq
            simp [Nat.testBit_or, hne] at h
            exact h
          · rw [maskKSubsets_high_bits n k' a ha j (by omega),
                maskKSubsets_high_bits n k' b hb j (by omega)]
        have hmap_nd : ∀ (l : List Nat), l.Nodup ->
            (∀ a ∈ l, ∀ b ∈ l, (a ||| 2 ^ n) = (b ||| 2 ^ n) -> a = b) ->
            (l.map (fun m => m ||| 2 ^ n)).Nodup := by
          intro l; induction l with
          | nil => intro _ _; simp
          | cons a tl ih2 =>
            intro hndl hinjl
            have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hndl
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih2 hnd_tl (fun x hx y hy =>
              hinjl x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
            intro hmem; rw [List.mem_map] at hmem
            obtain ⟨b, hb, heq⟩ := hmem
            have hba := hinjl b (List.mem_cons_of_mem a hb) a List.mem_cons_self heq
            subst hba; exact hnot hb
        exact hmap_nd _ hnd hinj
      · intro a ha b hb heq
        subst heq
        rw [List.mem_map] at ha
        obtain ⟨m', _, rfl⟩ := ha
        have hbit := maskKSubsets_high_bits n (k' + 1) (m' ||| 2 ^ n) hb n (Nat.le_refl n)
        rw [Nat.testBit_or, Nat.testBit_two_pow] at hbit
        simp at hbit

theorem toMask_mem_maskKSubsets {n k : Nat} (X : KVertex n k) :
    toMask X.1 ∈ maskKSubsets n k := by
  rw [mem_maskKSubsets_iff]
  refine ⟨fun j hj => ?_, by rw [fromMask_toMask]; exact X.2⟩
  rw [testBit_toMask]
  have hlt : ¬ j < n := by omega
  simp [hlt]

/-! ## Computable Sparse Coloring Checkers & Soundness Proofs -/

def lookupColor (entries : List (Nat × Nat)) (defaultCol : Nat) (m : Nat) : Nat :=
  match entries.find? (fun p => p.1 == m) with
  | some p => p.2
  | none => defaultCol

def liftSparseColoring {n k : Nat} (entries : List (Nat × Nat)) (defaultCol : Nat) :
    KVertex n k -> Nat :=
  fun X => lookupColor entries defaultCol (toMask X.1)

def nodupNatList : List Nat -> Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNatList xs

theorem nodupNatList_iff (l : List Nat) : nodupNatList l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupNatList]
  | cons a tl ih =>
    simp only [nodupNatList, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨fun hmem => ?_, h2⟩
      have he : tl.elem a = true := List.elem_eq_true_of_mem hmem
      rw [h1] at he; cases he
    · intro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases he : tl.elem a
      · rfl
      · exact absurd (List.mem_of_elem_eq_true he) h1

/-- Fast computable verifier for sparse partial CFON* witnesses (only scans `entries` per vertex).
    Checks valid domain (`1 <= k`, `2k <= n`, `1 <= q`), distinct valid `k`-subset masks, and
    colors in `0..q` (explicit zeros permitted and ignored for positive witnessing). Note that
    `verifier/verifier_frozen.py` additionally parses text files and enforces upper caps
    `k <= 6, n <= 26, q <= 16`. -/
def checkSparsePartialCFON (n k q : Nat) (entries : List (Nat × Nat)) : Bool :=
  let verts := maskKSubsets n k
  let colors := (List.range q).map (· + 1)
  decide (1 ≤ k ∧ 2 * k ≤ n ∧ 1 ≤ q) &&
  nodupNatList (entries.map Prod.fst) &&
  entries.all (fun p => verts.elem p.1 && decide (p.2 ≤ q)) &&
  verts.all (fun v =>
    colors.any (fun col =>
      entries.countP (fun p => (p.1 &&& v == 0) && (p.2 == col)) == 1))

/-- **Soundness of `checkSparsePartialCFON`:**
If `checkSparsePartialCFON n k q entries = true`, then `liftSparseColoring entries 0`
is a mathematically valid `IsPartialCFON n k q` coloring of `K(n, k)`! -/
theorem sound_checkSparsePartialCFON {n k q : Nat} {entries : List (Nat × Nat)}
    (hcheck : checkSparsePartialCFON n k q entries = true) :
    IsPartialCFON n k q (liftSparseColoring entries 0) := by
  unfold checkSparsePartialCFON at hcheck
  simp only [Bool.and_eq_true] at hcheck
  have ⟨⟨⟨_hdom, hnd_b⟩, hall_e⟩, hall_v⟩ := hcheck
  have hnd_keys : (entries.map Prod.fst).Nodup := (nodupNatList_iff _).mp hnd_b
  rw [List.all_eq_true] at hall_e hall_v
  -- Key lookup property when keys are Nodup:
  have hlookup_mem : ∀ p ∈ entries, lookupColor entries 0 p.1 = p.2 := by
    intro p hp
    unfold lookupColor
    cases hfind : entries.find? (fun r => r.1 == p.1) with
    | none =>
      have := List.find?_eq_none.mp hfind p hp
      simp at this
    | some r =>
      have hr_mem : r ∈ entries := List.mem_of_find?_eq_some hfind
      have hr_eq : r.1 = p.1 := by have := List.find?_some hfind; simp at this; exact this
      -- Since (entries.map Prod.fst).Nodup, r = p!
      have hpair_eq : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup ->
          ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 -> a = b := by
        intro l; induction l with
        | nil => intro _ _ ha; cases ha
        | cons x tl ih =>
          intro hnd' a ha b hb hab
          have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd'
          cases ha with
          | head =>
            cases hb with
            | head => rfl
            | tail _ hbt =>
              exact absurd (List.mem_map.mpr ⟨b, hbt, hab.symm⟩) hnot
          | tail _ hat =>
            cases hb with
            | head => exact absurd (List.mem_map.mpr ⟨a, hat, hab⟩) hnot
            | tail _ hbt => exact ih hnd_tl a hat b hbt hab
      have hrp := hpair_eq entries hnd_keys r hr_mem p hp hr_eq
      rw [hrp]
  have hlookup_pos_mem : ∀ m col, 1 ≤ col -> lookupColor entries 0 m = col -> (m, col) ∈ entries := by
    intro m col hpos hlk
    unfold lookupColor at hlk
    cases hfind : entries.find? (fun r => r.1 == m) with
    | none => simp [hfind] at hlk; omega
    | some r =>
      rw [hfind] at hlk
      have hr_mem := List.mem_of_find?_eq_some hfind
      have hr1 : r.1 = m := by have := List.find?_some hfind; simp at this; exact this
      have heq : r = (m, col) := Prod.ext hr1 hlk
      rw [← heq]; exact hr_mem
  have hnd_entries : entries.Nodup := by
    have hgen : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup -> l.Nodup := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x tl ih =>
        intro hnd'; have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd'
        rw [List.nodup_cons]
        exact ⟨fun hm => hnot (List.mem_map.mpr ⟨x, hm, rfl⟩), ih hnd_tl⟩
    exact hgen entries hnd_keys
  refine ⟨?_, ?_⟩
  · -- Palette bound <= q
    intro X
    unfold liftSparseColoring lookupColor
    cases hfind : entries.find? (fun p => p.1 == toMask X.1) with
    | none => simp
    | some p =>
      have hp := List.mem_of_find?_eq_some hfind
      have hpe := hall_e p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
      exact hpe.2
  · -- Unique witness for every X : KVertex n k
    intro X
    have hXm : toMask X.1 ∈ maskKSubsets n k := toMask_mem_maskKSubsets X
    have hXv := hall_v (toMask X.1) hXm
    rw [List.any_eq_true] at hXv
    obtain ⟨col, hcol_mem, hcnt1⟩ := hXv
    rw [List.mem_map] at hcol_mem
    obtain ⟨idx, hidx, rfl⟩ := hcol_mem
    rw [List.mem_range] at hidx
    rw [beq_iff_eq] at hcnt1
    -- Extract unique entry p0 ∈ entries matching (p.1 &&& toMask X.1 == 0) && (p.2 == idx + 1)
    have hex_p0 : ∃ p0 ∈ entries,
        ((p0.1 &&& toMask X.1 == 0) && (p0.2 == idx + 1)) = true ∧
        ∀ p ∈ entries, ((p.1 &&& toMask X.1 == 0) && (p.2 == idx + 1)) = true -> p = p0 := by
      have hgen : ∀ (l : List (Nat × Nat)) (f : Nat × Nat -> Bool), l.Nodup -> l.countP f = 1 ->
          ∃ a ∈ l, f a = true ∧ ∀ b ∈ l, f b = true -> b = a := by
        intro l f; induction l with
        | nil => intro _ h; simp at h
        | cons x tl ih =>
          intro hndl hc
          have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hndl
          simp only [List.countP_cons] at hc
          cases hfx : f x
          · simp only [hfx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
            obtain ⟨a, ha, hfa, hu⟩ := ih hnd_tl hc
            refine ⟨a, List.mem_cons_of_mem x ha, hfa, ?_⟩
            intro b hb hfb
            cases hb with
            | head => rw [hfx] at hfb; cases hfb
            | tail _ hbt => exact hu b hbt hfb
          · simp only [hfx, ↓reduceIte] at hc
            have hz : tl.countP f = 0 := by omega
            rw [List.countP_eq_zero] at hz
            refine ⟨x, List.mem_cons_self, hfx, ?_⟩
            intro b hb hfb
            cases hb with
            | head => rfl
            | tail _ hbt => exact absurd hfb (hz b hbt)
      exact hgen entries _ hnd_entries hcnt1
    obtain ⟨p0, hp0_mem, hp0_cond, hp0_uniq⟩ := hex_p0
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0_cond
    have hp0_v : p0.1 ∈ maskKSubsets n k := by
      have hpe := hall_e p0 hp0_mem
      simp only [Bool.and_eq_true] at hpe
      exact List.mem_of_elem_eq_true hpe.1
    have ⟨hp0_high, hp0_card⟩ := (mem_maskKSubsets_iff n k p0.1).mp hp0_v
    let Y : KVertex n k := ⟨fromMask n p0.1, hp0_card⟩
    have hY_mask : toMask Y.1 = p0.1 := toMask_fromMask hp0_high
    have hXY : KAdj X Y := by
      apply Subset.disj_symm
      rw [disj_iff_land_eq_zero, hY_mask, beq_iff_eq]
      exact hp0_cond.1
    refine ⟨idx + 1, by omega, by omega, Y, hXY, ?_, ?_⟩
    · unfold liftSparseColoring; rw [hY_mask, hlookup_mem p0 hp0_mem, hp0_cond.2]
    · intro Z hXZ hcZ
      have hZ_entry : (toMask Z.1, idx + 1) ∈ entries :=
        hlookup_pos_mem (toMask Z.1) (idx + 1) (by omega) hcZ
      have hZ_land : (toMask Z.1 &&& toMask X.1) = 0 := by
        have := (disj_iff_land_eq_zero Z.1 X.1).mp (Subset.disj_symm hXZ)
        exact beq_iff_eq.mp this
      have hZ_eq := hp0_uniq (toMask Z.1, idx + 1) hZ_entry (by simp [hZ_land])
      have hmask_eq : toMask Z.1 = p0.1 := congrArg Prod.fst hZ_eq
      apply Subtype.ext
      rw [← fromMask_toMask Z.1, hmask_eq]

/-- Computable verifier for full CFON witnesses (given sparse overrides + default color).
    Checks valid domain (`1 <= k`, `2k <= n`, `1 <= q`), `defaultCol in 1..q`, distinct valid
    `k`-subset masks, and override colors in `1..q`. -/
def checkFullCFON (n k q : Nat) (entries : List (Nat × Nat)) (defaultCol : Nat) : Bool :=
  let verts := maskKSubsets n k
  let colors := (List.range q).map (· + 1)
  decide (1 ≤ k ∧ 2 * k ≤ n ∧ 1 ≤ q) &&
  decide (1 ≤ defaultCol ∧ defaultCol ≤ q) &&
  nodupNatList (entries.map Prod.fst) &&
  entries.all (fun p => verts.elem p.1 && decide (1 ≤ p.2 ∧ p.2 ≤ q)) &&
  verts.all (fun v =>
    colors.any (fun col =>
      verts.countP (fun u => (u &&& v == 0) && (lookupColor entries defaultCol u == col)) == 1))

/-- **Soundness of `checkFullCFON`:**
If `checkFullCFON n k q entries defaultCol = true`, then `liftSparseColoring entries defaultCol`
is a mathematically valid `IsFullCFON n k q` coloring of `K(n, k)`! -/
theorem sound_checkFullCFON {n k q : Nat} {entries : List (Nat × Nat)} {defaultCol : Nat}
    (hcheck : checkFullCFON n k q entries defaultCol = true) :
    IsFullCFON n k q (liftSparseColoring entries defaultCol) := by
  unfold checkFullCFON at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have ⟨⟨⟨⟨_hdom, ⟨hd1, hdq⟩⟩, _hnd⟩, hall_e⟩, hall_v⟩ := hcheck
  rw [List.all_eq_true] at hall_e hall_v
  refine ⟨?_, ?_⟩
  · intro X
    unfold liftSparseColoring lookupColor
    cases hfind : entries.find? (fun p => p.1 == toMask X.1) with
    | none => exact ⟨hd1, hdq⟩
    | some p =>
      have hp := List.mem_of_find?_eq_some hfind
      have hpe := hall_e p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
      exact hpe.2
  · intro X
    have hXm := toMask_mem_maskKSubsets X
    have hXv := hall_v (toMask X.1) hXm
    rw [List.any_eq_true] at hXv
    obtain ⟨col, hcol_mem, hcnt1⟩ := hXv
    rw [List.mem_map] at hcol_mem
    obtain ⟨idx, hidx, rfl⟩ := hcol_mem
    rw [List.mem_range] at hidx
    rw [beq_iff_eq] at hcnt1
    have hex_u0 : ∃ u0 ∈ maskKSubsets n k,
        ((u0 &&& toMask X.1 == 0) && (lookupColor entries defaultCol u0 == idx + 1)) = true ∧
        ∀ u ∈ maskKSubsets n k,
          ((u &&& toMask X.1 == 0) && (lookupColor entries defaultCol u == idx + 1)) = true -> u = u0 := by
      have hgen : ∀ (l : List Nat) (f : Nat -> Bool), l.Nodup -> l.countP f = 1 ->
          ∃ a ∈ l, f a = true ∧ ∀ b ∈ l, f b = true -> b = a := by
        intro l f; induction l with
        | nil => intro _ h; simp at h
        | cons x tl ih =>
          intro hndl hc
          have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hndl
          simp only [List.countP_cons] at hc
          cases hfx : f x
          · simp only [hfx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
            obtain ⟨a, ha, hfa, hu⟩ := ih hnd_tl hc
            refine ⟨a, List.mem_cons_of_mem x ha, hfa, ?_⟩
            intro b hb hfb
            cases hb with
            | head => rw [hfx] at hfb; cases hfb
            | tail _ hbt => exact hu b hbt hfb
          · simp only [hfx, ↓reduceIte] at hc
            have hz : tl.countP f = 0 := by omega
            rw [List.countP_eq_zero] at hz
            refine ⟨x, List.mem_cons_self, hfx, ?_⟩
            intro b hb hfb
            cases hb with
            | head => rfl
            | tail _ hbt => exact absurd hfb (hz b hbt)
      exact hgen (maskKSubsets n k) _ (nodup_maskKSubsets n k) hcnt1
    obtain ⟨u0, hu0_mem, hu0_cond, hu0_uniq⟩ := hex_u0
    simp only [Bool.and_eq_true, beq_iff_eq] at hu0_cond
    have ⟨hu0_high, hu0_card⟩ := (mem_maskKSubsets_iff n k u0).mp hu0_mem
    let Y : KVertex n k := ⟨fromMask n u0, hu0_card⟩
    have hY_mask : toMask Y.1 = u0 := toMask_fromMask hu0_high
    have hXY : KAdj X Y := by
      apply Subset.disj_symm
      rw [disj_iff_land_eq_zero, hY_mask, beq_iff_eq]
      exact hu0_cond.1
    refine ⟨idx + 1, by omega, by omega, Y, hXY, ?_, ?_⟩
    · unfold liftSparseColoring; rw [hY_mask]; exact hu0_cond.2
    · intro Z hXZ hcZ
      have hZ_land : (toMask Z.1 &&& toMask X.1) = 0 := by
        have := (disj_iff_land_eq_zero Z.1 X.1).mp (Subset.disj_symm hXZ)
        exact beq_iff_eq.mp this
      have hZ_eq := hu0_uniq (toMask Z.1) (toMask_mem_maskKSubsets Z) (by simp [hZ_land]; exact hcZ)
      apply Subtype.ext
      rw [← fromMask_toMask Z.1, hZ_eq]

/-! ## Kernel-Checked Exact Witness Theorems (PURE `decide`, ZERO `native_decide`!) -/

/-- `F(6, 3) = 1`: `K(6, 3)` is a matching of 10 edges, so coloring all 20 vertices with color 1
is a valid full 1-coloring (kernel-checked via `decide`). -/
theorem k63_full_1 : ∃ c : KVertex 6 3 -> Nat, IsFullCFON 6 3 1 c :=
  ⟨liftSparseColoring [] 1, sound_checkFullCFON (by decide)⟩

/-- `F(8, 4) = 1`: `K(8, 4)` is a matching of 35 edges, so coloring all 70 vertices with color 1
is a valid full 1-coloring (kernel-checked via `decide`). -/
theorem k84_full_1 : ∃ c : KVertex 8 4 -> Nat, IsFullCFON 8 4 1 c :=
  ⟨liftSparseColoring [] 1, sound_checkFullCFON (by decide)⟩

/-- Exact sparse partial 2-coloring of `K(7, 3)` (20 positive vertices out of 35). -/
def k73Partial2Entries : List (Nat × Nat) :=
  [(35, 2), (13, 1), (37, 1), (69, 2), (25, 2), (41, 1), (22, 2), (38, 1),
   (26, 1), (42, 2), (74, 2), (82, 1), (98, 1), (28, 2), (44, 2), (76, 1),
   (84, 1), (100, 2), (56, 1), (112, 2)]

/-- `P(7, 3) ≤ 2` (kernel-checked via pure `decide`, zero `native_decide`). -/
theorem k73_partial_2 : ∃ c : KVertex 7 3 -> Nat, IsPartialCFON 7 3 2 c :=
  ⟨liftSparseColoring k73Partial2Entries 0, sound_checkSparsePartialCFON (by decide)⟩

/-- `F(7, 3) ≤ 3` via Remark 3 applied to `k73_partial_2`. -/
theorem k73_full_3 : ∃ c : KVertex 7 3 -> Nat, IsFullCFON 7 3 3 c := by
  obtain ⟨c, hc⟩ := k73_partial_2
  exact full_of_partial_succ hc

/-- Exact sparse partial 2-coloring of `K(8, 3)` (only 13 positive vertices out of 56!). -/
def k83Partial2Entries : List (Nat × Nat) :=
  [(35, 1), (13, 1), (73, 2), (145, 2), (70, 1), (42, 2), (82, 2), (146, 1),
   (140, 2), (100, 2), (88, 1), (104, 2), (168, 1)]

/-- `P(8, 3) ≤ 2` (kernel-checked via pure `decide`, zero `native_decide`). -/
theorem k83_partial_2 : ∃ c : KVertex 8 3 -> Nat, IsPartialCFON 8 3 2 c :=
  ⟨liftSparseColoring k83Partial2Entries 0, sound_checkSparsePartialCFON (by decide)⟩

/-- `F(8, 3) ≤ 3` via Remark 3 applied to `k83_partial_2`. -/
theorem k83_full_3 : ∃ c : KVertex 8 3 -> Nat, IsFullCFON 8 3 3 c := by
  obtain ⟨c, hc⟩ := k83_partial_2
  exact full_of_partial_succ hc

/-! ## Typed Checker Regression Tests (5 Boolean Edge Cases) -/

theorem parity_reject_full_dup : checkFullCFON 6 3 2 [(7, 1), (7, 2)] 1 = false := by decide
theorem parity_reject_full_bad_popcount : checkFullCFON 6 3 1 [(1, 1)] 1 = false := by decide
theorem parity_reject_full_oob_mask : checkFullCFON 6 3 1 [(67, 1)] 1 = false := by decide
theorem parity_accept_sparse_explicit_zero :
    checkSparsePartialCFON 7 3 2 (k73Partial2Entries ++ [(7, 0)]) = true := by decide
theorem parity_reject_out_of_domain :
    checkSparsePartialCFON 2 3 1 [] = false ∧ checkFullCFON 4 0 1 [] 1 = false := by decide

end KneserCFON
