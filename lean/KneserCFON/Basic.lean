/-
KneserCFON/Basic.lean
Pure Init-only Lean 4 formalization of finite subsets, binomial coefficients,
Kneser graph CFON / CFON* definitions, Remark 3 (full_of_partial_succ),
and Bhyravarapu et al. Lemma 36 (lemma36_partial_upper, full_upper_k_plus_2).
Zero Mathlib, zero external dependencies, zero sorry, zero native_decide.
-/

namespace KneserCFON

/-! ## Binomial coefficients -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k -> choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
      rw [choose_succ_succ, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
      rw [choose_succ_succ, choose_zero_right, choose_one_right n]
      omega

theorem choose_succ_self : ∀ n : Nat, choose (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by
      rw [choose_succ_succ, choose_succ_self n, choose_self (n + 1)]

theorem choose_mono_left : ∀ {m n k : Nat}, m ≤ n -> choose m k ≤ choose n k := by
  intro m n k h
  induction h with
  | refl => exact Nat.le_refl _
  | @step n' _ ih =>
    cases k with
    | zero => simp [choose_zero_right]
    | succ k' =>
      rw [choose_succ_succ]
      omega

theorem two_mul_choose_add_two : ∀ k : Nat, 2 * choose (k + 2) k = (k + 2) * (k + 1)
  | 0 => rfl
  | k + 1 => by
      rw [choose_succ_succ, Nat.mul_add, two_mul_choose_add_two k, choose_succ_self (k + 1)]
      have h1 : (k + 2) * (k + 1) + 2 * (k + 2) = (k + 3) * (k + 2) := by
        calc (k + 2) * (k + 1) + 2 * (k + 2)
            = (k + 2) * (k + 1) + (k + 2) * 2 := by rw [Nat.mul_comm 2 (k + 2)]
          _ = (k + 2) * ((k + 1) + 2) := by rw [← Nat.mul_add]
          _ = (k + 2) * (k + 3) := by rfl
          _ = (k + 3) * (k + 2) := by rw [Nat.mul_comm]
      exact h1

theorem choose_add_two_gt (k : Nat) (hk : 1 ≤ k) : k + 1 < choose (k + 2) k := by
  have h := two_mul_choose_add_two k
  have h2 : 2 * (k + 1) < (k + 2) * (k + 1) := by
    have : 2 < k + 2 := by omega
    exact Nat.mul_lt_mul_of_pos_right this (by omega)
  omega

/-! ## Finite subsets of `Fin n` as Boolean predicates -/

abbrev Subset (n : Nat) := Fin n -> Bool

namespace Subset

def empty {n : Nat} : Subset n := fun _ => false

def univ {n : Nat} : Subset n := fun _ => true

def singleton {n : Nat} (x : Fin n) : Subset n := fun i => decide (i = x)

def insert {n : Nat} (x : Fin n) (s : Subset n) : Subset n :=
  fun i => decide (i = x) || s i

def erase {n : Nat} (x : Fin n) (s : Subset n) : Subset n :=
  fun i => !decide (i = x) && s i

def union {n : Nat} (s t : Subset n) : Subset n := fun i => s i || t i

def inter {n : Nat} (s t : Subset n) : Subset n := fun i => s i && t i

def sdiff {n : Nat} (s t : Subset n) : Subset n := fun i => s i && !t i

def compl {n : Nat} (s : Subset n) : Subset n := fun i => !s i

def Sub {n : Nat} (s t : Subset n) : Prop :=
  ∀ i : Fin n, s i = true -> t i = true

def Disj {n : Nat} (s t : Subset n) : Prop :=
  ∀ i : Fin n, s i = true -> t i = false

def card {n : Nat} (s : Subset n) : Nat :=
  (List.finRange n).countP s

@[ext]
theorem ext {n : Nat} {s t : Subset n} (h : ∀ i, s i = t i) : s = t :=
  funext h

def decEq_aux {n : Nat} (s t : Subset n) :
    Decidable (s = t) :=
  match inferInstanceAs (Decidable (∀ i : Fin n, s i = t i)) with
  | isTrue h => isTrue (ext h)
  | isFalse h => isFalse (fun heq => h (fun _ => heq ▸ rfl))

instance instDecidableEq {n : Nat} : DecidableEq (Subset n) := decEq_aux

instance instDecidableSub {n : Nat} (s t : Subset n) : Decidable (Sub s t) :=
  inferInstanceAs (Decidable (∀ i : Fin n, s i = true -> t i = true))

instance instDecidableDisj {n : Nat} (s t : Subset n) : Decidable (Disj s t) :=
  inferInstanceAs (Decidable (∀ i : Fin n, s i = true -> t i = false))

theorem sub_refl {n : Nat} (s : Subset n) : Sub s s := fun _ h => h

theorem sub_trans {n : Nat} {r s t : Subset n} (h1 : Sub r s) (h2 : Sub s t) : Sub r t :=
  fun i hi => h2 i (h1 i hi)

theorem sub_antisymm {n : Nat} {s t : Subset n} (h1 : Sub s t) (h2 : Sub t s) : s = t := by
  apply ext
  intro i
  cases hsi : s i <;> cases hti : t i
  · rfl
  · exact absurd (h2 i hti) (by simp [hsi])
  · exact absurd (h1 i hsi) (by simp [hti])
  · rfl

theorem disj_symm {n : Nat} {s t : Subset n} (h : Disj s t) : Disj t s := by
  intro i hti
  cases hsi : s i
  · rfl
  · exact absurd hti (by simp [h i hsi])

theorem disj_iff_sub_compl {n : Nat} {s t : Subset n} :
    Disj s t ↔ Sub s (compl t) := by
  constructor
  · intro h i hi
    simp [compl, h i hi]
  · intro h i hi
    have := h i hi
    simp [compl] at this
    exact this

/-! ### Generic `countP` lemmas on arbitrary lists -/

theorem countP_union_add_inter {α : Type} (l : List α) (p q : α -> Bool) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
      l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_sdiff_add_inter {α : Type} (l : List α) (p q : α -> Bool) :
    l.countP (fun x => p x && !q x) + l.countP (fun x => p x && q x) = l.countP p := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_compl_add {α : Type} (l : List α) (p : α -> Bool) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem countP_le_of_imp {α : Type} (l : List α) (p q : α -> Bool)
    (h : ∀ x ∈ l, p x = true -> q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    simp only [List.countP_cons]
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases q a <;> simp <;> omega
    · have hqa := h a List.mem_cons_self hpa
      simp [hqa]
      omega

theorem countP_eq_of_imp_ge {α : Type} (l : List α) (p q : α -> Bool)
    (himp : ∀ x ∈ l, p x = true -> q x = true)
    (hge : l.countP q ≤ l.countP p) :
    ∀ x ∈ l, p x = q x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    have himp_tl : ∀ x ∈ tl, p x = true -> q x = true :=
      fun x hx => himp x (List.mem_cons_of_mem a hx)
    have hle_tl : tl.countP p ≤ tl.countP q := countP_le_of_imp tl p q himp_tl
    simp only [List.countP_cons] at hge
    cases hpa : p a <;> cases hqa : q a
    · intro x hx
      cases hx with
      | head => simp [hpa, hqa]
      | tail _ hxt => exact ih himp_tl (by simp [hpa, hqa] at hge; omega) x hxt
    · simp [hpa, hqa] at hge
      omega
    · have := himp a List.mem_cons_self hpa
      rw [hqa] at this
      cases this
    · intro x hx
      cases hx with
      | head => simp [hpa, hqa]
      | tail _ hxt => exact ih himp_tl (by simp [hpa, hqa] at hge; omega) x hxt

theorem countP_eq_singleton {α : Type} [DecidableEq α] (l : List α) (x : α)
    (hnodup : l.Nodup) (hmem : x ∈ l) :
    l.countP (fun i => decide (i = x)) = 1 := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    have ⟨hnotmem, hnodup_tl⟩ := List.nodup_cons.mp hnodup
    simp only [List.countP_cons]
    by_cases hax : a = x
    · subst hax
      have hzero : tl.countP (fun i => decide (i = a)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [decide_eq_true_eq]
        intro hy'
        subst hy'
        exact hnotmem hy
      simp [hzero]
    · have hmem_tl : x ∈ tl := by
        cases hmem with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      simp [hax, ih hnodup_tl hmem_tl]

theorem exists_mem_of_countP_pos {α : Type} (l : List α) (p : α -> Bool)
    (h : 0 < l.countP p) : ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp at h
  | cons a tl ih =>
    simp only [List.countP_cons] at h
    cases hpa : p a
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨x, hx, hpx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
    · exact ⟨a, List.mem_cons_self, hpa⟩

theorem length_filter_eq_countP {α : Type} (p : α -> Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [ih]

/-! ### Cardinality properties of `Subset n` -/

theorem card_empty {n : Nat} : card (empty (n := n)) = 0 := by
  unfold card empty
  rw [List.countP_eq_zero]
  intro _ _; simp

theorem card_univ {n : Nat} : card (univ (n := n)) = n := by
  unfold card univ
  rw [List.countP_true, List.length_finRange]

theorem card_singleton {n : Nat} (x : Fin n) : card (singleton x) = 1 :=
  countP_eq_singleton (List.finRange n) x (List.nodup_finRange n) (List.mem_finRange x)

theorem card_union_add_card_inter {n : Nat} (s t : Subset n) :
    card (union s t) + card (inter s t) = card s + card t :=
  countP_union_add_inter (List.finRange n) s t

theorem card_union_le {n : Nat} (s t : Subset n) :
    card (union s t) ≤ card s + card t := by
  have h := card_union_add_card_inter s t
  omega

theorem card_union_of_disj {n : Nat} {s t : Subset n} (h : Disj s t) :
    card (union s t) = card s + card t := by
  have hinter : card (inter s t) = 0 := by
    unfold card inter
    rw [List.countP_eq_zero]
    intro x _
    cases hsx : s x
    · simp
    · simp [h x hsx]
  have hsum := card_union_add_card_inter s t
  omega

theorem card_sdiff_add_card_inter {n : Nat} (s t : Subset n) :
    card (sdiff s t) + card (inter s t) = card s :=
  countP_sdiff_add_inter (List.finRange n) s t

theorem card_union_eq_card_add_sdiff {n : Nat} (s t : Subset n) :
    card (union s t) = card s + card (sdiff t s) := by
  have h1 := card_union_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  have hcomm : inter s t = inter t s := by
    apply ext; intro i; exact Bool.and_comm (s i) (t i)
  rw [hcomm] at h1
  omega

theorem card_compl_add {n : Nat} (s : Subset n) : card (compl s) + card s = n := by
  have h := countP_compl_add (List.finRange n) s
  rw [List.length_finRange] at h
  exact h

theorem card_le_n {n : Nat} (s : Subset n) : card s ≤ n := by
  have h := card_compl_add s
  omega

theorem card_le_of_sub {n : Nat} {s t : Subset n} (h : Sub s t) : card s ≤ card t :=
  countP_le_of_imp (List.finRange n) s t (fun x _ hx => h x hx)

theorem eq_of_sub_of_card_le {n : Nat} {s t : Subset n}
    (hsub : Sub s t) (hge : card t ≤ card s) : s = t := by
  apply ext
  intro i
  exact countP_eq_of_imp_ge (List.finRange n) s t (fun x _ hx => hsub x hx) hge i (List.mem_finRange i)

theorem card_insert_of_not_mem {n : Nat} {x : Fin n} {s : Subset n} (hx : s x = false) :
    card (insert x s) = card s + 1 := by
  have hdisj : Disj (singleton x) s := by
    intro i hi
    simp [singleton] at hi
    subst hi
    exact hx
  have heq : insert x s = union (singleton x) s := rfl
  rw [heq, card_union_of_disj hdisj, card_singleton]
  omega

theorem card_insert_le {n : Nat} (x : Fin n) (s : Subset n) :
    card (insert x s) ≤ card s + 1 := by
  cases hx : s x
  · rw [card_insert_of_not_mem hx]
    exact Nat.le_refl _
  · have : insert x s = s := by
      apply ext; intro i
      unfold insert
      by_cases hix : i = x
      · subst hix; simp [hx]
      · simp [hix]
    rw [this]; omega

theorem card_erase_of_mem {n : Nat} {x : Fin n} {s : Subset n} (hx : s x = true) :
    card (erase x s) + 1 = card s := by
  have hsub : insert x (erase x s) = s := by
    apply ext; intro i
    unfold insert erase
    by_cases hix : i = x
    · subst hix; simp [hx]
    · simp [hix]
  have hnot : erase x s x = false := by simp [erase]
  have h := card_insert_of_not_mem hnot
  rw [hsub] at h
  omega

theorem exists_mem_of_card_pos {n : Nat} {s : Subset n} (h : 0 < card s) :
    ∃ x : Fin n, s x = true := by
  obtain ⟨x, _, hx⟩ := exists_mem_of_countP_pos (List.finRange n) s h
  exact ⟨x, hx⟩

theorem exists_not_mem_of_card_lt {n : Nat} {s : Subset n} (h : card s < n) :
    ∃ x : Fin n, s x = false := by
  have hc : 0 < card (compl s) := by
    have := card_compl_add s
    omega
  obtain ⟨x, hx⟩ := exists_mem_of_card_pos hc
  simp [compl] at hx
  exact ⟨x, hx⟩

theorem exists_mem_sdiff_of_card_lt {n : Nat} {s t : Subset n}
    (hsub : Sub s t) (hlt : card s < card t) :
    ∃ x : Fin n, t x = true ∧ s x = false := by
  have hinter : inter t s = s := by
    apply ext; intro i
    unfold inter
    cases hsi : s i
    · simp
    · simp [hsub i hsi]
  have hsd := card_sdiff_add_card_inter t s
  rw [hinter] at hsd
  have hpos : 0 < card (sdiff t s) := by omega
  obtain ⟨x, hx⟩ := exists_mem_of_card_pos hpos
  simp [sdiff] at hx
  exact ⟨x, hx.1, hx.2⟩

theorem exists_sub_of_card_le {n : Nat} (A : Subset n) :
    ∀ r : Nat, r ≤ card A -> ∃ B : Subset n, Sub B A ∧ card B = r := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨empty, fun _ h => by simp [empty] at h, card_empty⟩
  | succ r ih =>
    intro hr
    obtain ⟨B, hBA, hcardB⟩ := ih (by omega)
    have hlt : card B < card A := by omega
    obtain ⟨x, hxA, hxB⟩ := exists_mem_sdiff_of_card_lt hBA hlt
    refine ⟨insert x B, ?_, ?_⟩
    · intro i hi
      simp [insert] at hi
      cases hi with
      | inl hix => subst hix; exact hxA
      | inr hiB => exact hBA i hiB
    · rw [card_insert_of_not_mem hxB, hcardB]

theorem exists_sup_of_card_le {n : Nat} (A : Subset n) (r : Nat)
    (h1 : card A ≤ r) (h2 : r ≤ n) :
    ∃ B : Subset n, Sub A B ∧ card B = r := by
  have hcompl : r - card A ≤ card (compl A) := by
    have := card_compl_add A
    omega
  obtain ⟨D, hDA, hcardD⟩ := exists_sub_of_card_le (compl A) (r - card A) hcompl
  have hdisj : Disj A D := by
    intro i hiA
    cases hDi : D i
    · rfl
    · have := hDA i hDi
      simp [compl, hiA] at this
  refine ⟨union A D, fun i hi => by simp [union, hi], ?_⟩
  rw [card_union_of_disj hdisj, hcardD]
  omega

/-! ### List injection and Pigeonhole Principle -/

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup -> (∀ x ∈ l1, x ∈ l2) -> l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a tl ih =>
    intro l2 hnodup hsub
    have ⟨hnotmem, hnodup_tl⟩ := List.nodup_cons.mp hnodup
    have ha2 : a ∈ l2 := hsub a List.mem_cons_self
    let l2' := l2.erase a
    have hlen_erase : l2'.length + 1 = l2.length := by
      have h1 : l2'.length = l2.length - 1 := List.length_erase_of_mem ha2
      have hpos : 0 < l2.length := List.length_pos_of_mem ha2
      omega
    have hsub' : ∀ x ∈ tl, x ∈ l2' := by
      intro x hxt
      have hxa : x ≠ a := fun heq => hnotmem (heq ▸ hxt)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem a hxt))
    have hle := ih l2' hnodup_tl hsub'
    simp only [List.length_cons]
    omega

theorem length_le_of_inj_on_list {α β : Type} [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α -> β)
    (hnodup : l1.Nodup)
    (hmaps : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y -> x = y) :
    l1.length ≤ l2.length := by
  have hmap_nodup : (l1.map f).Nodup := by
    induction l1 with
    | nil => simp
    | cons a tl ih =>
      have ⟨hnotmem, hnodup_tl⟩ := List.nodup_cons.mp hnodup
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnodup_tl (fun x hx => hmaps x (List.mem_cons_of_mem a hx))
        (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hytl, hfy⟩ := hmem
      have hya := hinj y (List.mem_cons_of_mem a hytl) a List.mem_cons_self hfy
      subst hya
      exact hnotmem hytl
  have hsub : ∀ b ∈ l1.map f, b ∈ l2 := by
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    exact hmaps x hx
  have hle := nodup_length_le_of_subset (l1.map f) l2 hmap_nodup hsub
  rw [List.length_map] at hle
  exact hle

theorem pigeonhole_list {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α -> β)
    (hnodup : l1.Nodup)
    (hmaps : ∀ x ∈ l1, f x ∈ l2)
    (hlt : l2.length < l1.length) :
    ∃ x ∈ l1, ∃ y ∈ l1, x ≠ y ∧ f x = f y := by
  induction l1 generalizing l2 with
  | nil => simp at hlt
  | cons a tl ih =>
    have ⟨hnotmem, hnodup_tl⟩ := List.nodup_cons.mp hnodup
    by_cases hdup : f a ∈ tl.map f
    · rw [List.mem_map] at hdup
      obtain ⟨y, hytl, hfy⟩ := hdup
      have hay : a ≠ y := fun heq => hnotmem (heq ▸ hytl)
      exact ⟨a, List.mem_cons_self, y, List.mem_cons_of_mem a hytl, hay, hfy.symm⟩
    · have ha2 : f a ∈ l2 := hmaps a List.mem_cons_self
      let l2' := l2.erase (f a)
      have hlen_erase : l2'.length = l2.length - 1 := List.length_erase_of_mem ha2
      have hpos : 0 < l2.length := List.length_pos_of_mem ha2
      have hmaps' : ∀ x ∈ tl, f x ∈ l2' := by
        intro x hxt
        have hne : f x ≠ f a := fun heq => hdup (List.mem_map.mpr ⟨x, hxt, heq⟩)
        exact (List.mem_erase_of_ne hne).mpr (hmaps x (List.mem_cons_of_mem a hxt))
      simp only [List.length_cons] at hlt
      obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := ih l2' hnodup_tl hmaps' (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, y, List.mem_cons_of_mem a hy, hxy, hfxy⟩

/-! ### Exact enumeration of `k`-subsets of a subset `A : Subset n` -/

def subsetsOfList {n : Nat} : List (Fin n) -> Nat -> List (Subset n)
  | _, 0 => [empty]
  | [], _ + 1 => []
  | x :: xs, k + 1 =>
      (subsetsOfList xs k).map (insert x) ++ subsetsOfList xs (k + 1)

theorem length_subsetsOfList {n : Nat} (xs : List (Fin n)) (k : Nat) :
    (subsetsOfList xs k).length = choose xs.length k := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k' => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [subsetsOfList, List.length_append, List.length_map, List.length_cons,
        choose_succ_succ]
      rw [ih k', ih (k' + 1)]

theorem mem_subsetsOfList {n : Nat} (xs : List (Fin n)) (k : Nat) (hnodup : xs.Nodup)
    (s : Subset n) :
    s ∈ subsetsOfList xs k ↔ (∀ i : Fin n, s i = true -> i ∈ xs) ∧ card s = k := by
  induction xs generalizing k s with
  | nil =>
    cases k with
    | zero =>
      simp only [subsetsOfList, List.mem_singleton]
      constructor
      · intro hs
        subst hs
        exact ⟨fun _ h => by simp [empty] at h, card_empty⟩
      · intro ⟨hsub, _⟩
        apply ext
        intro i
        cases hsi : s i
        · rfl
        · exact absurd (hsub i hsi) (List.not_mem_nil)
    | succ k' =>
      simp only [subsetsOfList, List.not_mem_nil, false_iff]
      intro ⟨hsub, hcard⟩
      obtain ⟨i, hi⟩ := exists_mem_of_card_pos (by omega : 0 < card s)
      exact hsub i hi
  | cons x xs ih =>
    have ⟨hnotmem, hnodup_xs⟩ := List.nodup_cons.mp hnodup
    cases k with
    | zero =>
      simp only [subsetsOfList, List.mem_singleton]
      constructor
      · intro hs
        subst hs
        exact ⟨fun _ h => by simp [empty] at h, card_empty⟩
      · intro ⟨_, hcard⟩
        apply ext
        intro i
        cases hsi : s i
        · rfl
        · have hle : card (singleton i) ≤ card s := card_le_of_sub (fun j hj => by
            simp [singleton] at hj; subst hj; exact hsi)
          rw [card_singleton] at hle
          omega
    | succ k' =>
      simp only [subsetsOfList, List.mem_append, List.mem_map]
      constructor
      · intro hmem
        cases hmem with
        | inl hleft =>
          obtain ⟨t, ht, rfl⟩ := hleft
          obtain ⟨htsub, htcard⟩ := (ih k' hnodup_xs t).mp ht
          have htx : t x = false := by
            cases htx' : t x
            · rfl
            · exact absurd (htsub x htx') hnotmem
          refine ⟨?_, ?_⟩
          · intro i hi
            simp [insert] at hi
            cases hi with
            | inl hix => subst hix; exact List.mem_cons_self
            | inr hit => exact List.mem_cons_of_mem x (htsub i hit)
          · rw [card_insert_of_not_mem htx, htcard]
        | inr hright =>
          obtain ⟨hsub, hcard⟩ := (ih (k' + 1) hnodup_xs s).mp hright
          exact ⟨fun i hi => List.mem_cons_of_mem x (hsub i hi), hcard⟩
      · intro ⟨hsub, hcard⟩
        cases hsx : s x
        · right
          rw [ih (k' + 1) hnodup_xs s]
          refine ⟨?_, hcard⟩
          intro i hi
          have hmem := hsub i hi
          cases hmem with
          | head => rw [hsx] at hi; cases hi
          | tail _ hm => exact hm
        · left
          refine ⟨erase x s, ?_, ?_⟩
          · rw [ih k' hnodup_xs (erase x s)]
            refine ⟨?_, ?_⟩
            · intro i hi
              simp [erase] at hi
              have hmem := hsub i hi.2
              cases hmem with
              | head => exact absurd rfl hi.1
              | tail _ hm => exact hm
            · have := card_erase_of_mem hsx
              omega
          · apply ext; intro i
            unfold insert erase
            by_cases hix : i = x
            · subst hix; simp [hsx]
            · simp [hix]

theorem nodup_subsetsOfList {n : Nat} (xs : List (Fin n)) (k : Nat) (hnodup : xs.Nodup) :
    (subsetsOfList xs k).Nodup := by
  induction xs generalizing k with
  | nil =>
    cases k <;> simp [subsetsOfList]
  | cons x xs ih =>
    have ⟨hnotmem, hnodup_xs⟩ := List.nodup_cons.mp hnodup
    cases k with
    | zero => simp [subsetsOfList]
    | succ k' =>
      simp only [subsetsOfList, List.nodup_append]
      refine ⟨?_, ih (k' + 1) hnodup_xs, ?_⟩
      · -- Nodup of map (insert x) (subsetsOfList xs k')
        have hnd := ih k' hnodup_xs
        have hinj : ∀ s ∈ subsetsOfList xs k', ∀ t ∈ subsetsOfList xs k',
            insert x s = insert x t -> s = t := by
          intro s hs t ht heq
          have hssub := ((mem_subsetsOfList xs k' hnodup_xs s).mp hs).1
          have htsub := ((mem_subsetsOfList xs k' hnodup_xs t).mp ht).1
          apply ext; intro i
          by_cases hix : i = x
          · subst hix
            cases hsi : s i
            · cases hti : t i
              · rfl
              · exact absurd (htsub i hti) hnotmem
            · exact absurd (hssub i hsi) hnotmem
          · have hi := congrArg (fun f => f i) heq
            simp [insert, hix] at hi
            exact hi
        -- Prove map Nodup from Nodup + injectivity on list
        clear ih
        have hmap_nodup : ∀ (lst : List (Subset n)), lst.Nodup ->
            (∀ s ∈ lst, ∀ t ∈ lst, insert x s = insert x t -> s = t) ->
            (lst.map (insert x)).Nodup := by
          intro lst
          induction lst with
          | nil => intro _ _; simp
          | cons a tl ih2 =>
            intro hnd_l hinj_l
            have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd_l
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih2 hnd_tl (fun s hs t ht =>
              hinj_l s (List.mem_cons_of_mem a hs) t (List.mem_cons_of_mem a ht))⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨t, ht, heq⟩ := hmem
            have hta := hinj_l t (List.mem_cons_of_mem a ht) a List.mem_cons_self heq
            subst hta
            exact hnot ht
        exact hmap_nodup _ hnd hinj
      · -- Disjointness between the two halves
        intro s hs1 t ht2 heq
        subst heq
        rw [List.mem_map] at hs1
        obtain ⟨u, _, rfl⟩ := hs1
        have hsub2 := ((mem_subsetsOfList xs (k' + 1) hnodup_xs (insert x u)).mp ht2).1
        have hxmem : x ∈ xs := hsub2 x (by simp [insert])
        exact hnotmem hxmem

def kSubsetsOf {n : Nat} (A : Subset n) (k : Nat) : List (Subset n) :=
  subsetsOfList ((List.finRange n).filter A) k

theorem nodup_kSubsetsOf {n : Nat} (A : Subset n) (k : Nat) :
    (kSubsetsOf A k).Nodup :=
  nodup_subsetsOfList _ k ((List.nodup_finRange n).filter A)

theorem length_kSubsetsOf {n : Nat} (A : Subset n) (k : Nat) :
    (kSubsetsOf A k).length = choose (card A) k := by
  unfold kSubsetsOf card
  rw [length_subsetsOfList, length_filter_eq_countP]

theorem mem_kSubsetsOf {n : Nat} (A : Subset n) (k : Nat) (s : Subset n) :
    s ∈ kSubsetsOf A k ↔ Sub s A ∧ card s = k := by
  unfold kSubsetsOf
  rw [mem_subsetsOfList _ k ((List.nodup_finRange n).filter A)]
  constructor
  · intro ⟨hsub, hcard⟩
    refine ⟨fun i hi => ?_, hcard⟩
    have := List.mem_filter.mp (hsub i hi)
    exact this.2
  · intro ⟨hsub, hcard⟩
    refine ⟨fun i hi => ?_, hcard⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange i, hsub i hi⟩

end Subset

/-! ## Kneser Graph `K(n, k)` and CFON / CFON* Definitions -/

abbrev KVertex (n k : Nat) := { s : Subset n // Subset.card s = k }

def KAdj {n k : Nat} (X Y : KVertex n k) : Prop :=
  Subset.Disj X.1 Y.1

theorem KAdj.symm {n k : Nat} {X Y : KVertex n k} (h : KAdj X Y) : KAdj Y X :=
  Subset.disj_symm h

def HasUniqueWitness {n k : Nat} (c : KVertex n k -> Nat) (q : Nat)
    (X : KVertex n k) (col : Nat) : Prop :=
  1 ≤ col ∧ col ≤ q ∧
    ∃ Y : KVertex n k, KAdj X Y ∧ c Y = col ∧
      ∀ Z : KVertex n k, KAdj X Z -> c Z = col -> Z = Y

def IsPartialCFON (n k q : Nat) (c : KVertex n k -> Nat) : Prop :=
  (∀ X : KVertex n k, c X ≤ q) ∧
  (∀ X : KVertex n k, ∃ col : Nat, HasUniqueWitness c q X col)

def IsFullCFON (n k q : Nat) (c : KVertex n k -> Nat) : Prop :=
  (∀ X : KVertex n k, 1 ≤ c X ∧ c X ≤ q) ∧
  (∀ X : KVertex n k, ∃ col : Nat, HasUniqueWitness c q X col)

/-! ## Remark 3: Partial `q`-coloring implies Full `(q + 1)`-coloring -/

theorem full_of_partial_succ {n k q : Nat} {c : KVertex n k -> Nat}
    (hc : IsPartialCFON n k q c) :
    ∃ c' : KVertex n k -> Nat, IsFullCFON n k (q + 1) c' := by
  let c' : KVertex n k -> Nat := fun X => if c X = 0 then q + 1 else c X
  refine ⟨c', ?_, ?_⟩
  · intro X
    dsimp only [c']
    split
    · omega
    · have := hc.1 X
      omega
  · intro X
    obtain ⟨col, hcol1, hcolq, Y, hXY, hcY, huniq⟩ := hc.2 X
    refine ⟨col, hcol1, by omega, Y, hXY, ?_, ?_⟩
    · dsimp only [c']
      rw [hcY]
      split
      · omega
      · rfl
    · intro Z hXZ hc'Z
      dsimp only [c'] at hc'Z
      split at hc'Z
      · omega
      · exact huniq Z hXZ hc'Z

/-! ## Bhyravarapu et al. Lemma 36: `P(n, k) ≤ k + 1` for all `n ≥ 2k + 1` -/

/-- Maximum element index of a subset inside `Fin n` (0 if empty). -/
def maxIdxAux {n : Nat} (s : Subset n) : Nat -> Nat
  | 0 => 0
  | m + 1 =>
    if h : m < n then
      if s ⟨m, h⟩ = true then m else maxIdxAux s m
    else maxIdxAux s m

theorem maxIdxAux_mem {n : Nat} (s : Subset n) :
    ∀ m : Nat, (∃ i : Fin n, i.val < m ∧ s i = true) ->
      ∃ h : maxIdxAux s m < n,
        maxIdxAux s m < m ∧ s ⟨maxIdxAux s m, h⟩ = true ∧
        ∀ j : Fin n, j.val < m -> s j = true -> j.val ≤ maxIdxAux s m := by
  intro m
  induction m with
  | zero =>
    intro ⟨i, hi, _⟩
    exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro ⟨i, hi, hsi⟩
    by_cases hmn : m < n
    · cases hsm : s ⟨m, hmn⟩
      · have hval : maxIdxAux s (m + 1) = maxIdxAux s m := by
          simp [maxIdxAux, hmn, hsm]
        have him : i.val < m := by
          have hne : i.val ≠ m := by
            intro heq
            have : i = ⟨m, hmn⟩ := Fin.ext heq
            rw [this, hsm] at hsi
            cases hsi
          omega
        obtain ⟨h1, h2, h3, h4⟩ := ih ⟨i, him, hsi⟩
        have h1' : maxIdxAux s (m + 1) < n := by rw [hval]; exact h1
        refine ⟨h1', by rw [hval]; exact Nat.lt_succ_of_lt h2, ?_, ?_⟩
        · have hfin : (⟨maxIdxAux s (m + 1), h1'⟩ : Fin n) = ⟨maxIdxAux s m, h1⟩ :=
            Fin.ext hval
          rw [hfin]; exact h3
        · intro j hjm hsj
          have hne : j.val ≠ m := by
            intro heq
            have : j = ⟨m, hmn⟩ := Fin.ext heq
            rw [this, hsm] at hsj
            cases hsj
          rw [hval]
          exact h4 j (by omega) hsj
      · have hval : maxIdxAux s (m + 1) = m := by
          simp [maxIdxAux, hmn, hsm]
        have h1' : maxIdxAux s (m + 1) < n := by rw [hval]; exact hmn
        refine ⟨h1', by rw [hval]; exact Nat.lt_succ_self m, ?_, ?_⟩
        · have hfin : (⟨maxIdxAux s (m + 1), h1'⟩ : Fin n) = ⟨m, hmn⟩ := Fin.ext hval
          rw [hfin]; exact hsm
        · intro j hjm _
          rw [hval]; omega
    · have hval : maxIdxAux s (m + 1) = maxIdxAux s m := by
        simp [maxIdxAux, hmn]
      have him : i.val < m := by have := i.isLt; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih ⟨i, him, hsi⟩
      have h1' : maxIdxAux s (m + 1) < n := by rw [hval]; exact h1
      refine ⟨h1', by rw [hval]; exact Nat.lt_succ_of_lt h2, ?_, ?_⟩
      · have hfin : (⟨maxIdxAux s (m + 1), h1'⟩ : Fin n) = ⟨maxIdxAux s m, h1⟩ :=
          Fin.ext hval
        rw [hfin]; exact h3
      · intro j hjm hsj
        have := j.isLt
        rw [hval]
        exact h4 j (by omega) hsj

/-- Take the first `r` elements of a list of `Fin n` as a `Subset n`. -/
def listToSubset {n : Nat} (l : List (Fin n)) : Subset n :=
  fun i => decide (i ∈ l)

theorem card_listToSubset {n : Nat} (l : List (Fin n)) (hnodup : l.Nodup) :
    Subset.card (listToSubset l) = l.length := by
  unfold Subset.card listToSubset
  have h1 : ∀ (xs : List (Fin n)), xs.Nodup ->
      (∀ x ∈ l, x ∈ xs) -> xs.countP (fun i => decide (i ∈ l)) = l.length := by
    intro xs hxs hsub
    rw [← Subset.length_filter_eq_countP]
    have hnd_f : (xs.filter (fun i => decide (i ∈ l))).Nodup := hxs.filter _
    have h12 : (xs.filter (fun i => decide (i ∈ l))).length ≤ l.length :=
      Subset.nodup_length_le_of_subset _ _ hnd_f (fun x hx => by
        have := (List.mem_filter.mp hx).2
        simp at this
        exact this)
    have h21 : l.length ≤ (xs.filter (fun i => decide (i ∈ l))).length :=
      Subset.nodup_length_le_of_subset _ _ hnodup (fun x hx =>
        List.mem_filter.mpr ⟨hsub x hx, by simp [hx]⟩)
    omega
  exact h1 (List.finRange n) (List.nodup_finRange n) (fun x _ => List.mem_finRange x)

/-- Prefix of `List.finRange n` with values `< m`. -/
def finRangeLt (n m : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i.val < m))

theorem length_finRangeLt {n m : Nat} (hmn : m ≤ n) :
    (finRangeLt n m).length = m := by
  unfold finRangeLt
  have hmap : ((List.finRange n).filter (fun i => decide (i.val < m))).length =
      (List.finRange m).length := by
    have hnd1 : ((List.finRange n).filter (fun i => decide (i.val < m))).Nodup :=
      (List.nodup_finRange n).filter _
    have h12 : ((List.finRange n).filter (fun i => decide (i.val < m))).length ≤
        (List.finRange m).length := by
      by_cases hm0 : m = 0
      · subst hm0
        have : (List.finRange n).filter (fun i => decide (i.val < 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x _; simp
        rw [this]; simp
      · refine Subset.length_le_of_inj_on_list _ (List.finRange m)
          (fun i => if h : i.val < m then ⟨i.val, h⟩ else ⟨0, Nat.pos_of_ne_zero hm0⟩)
          hnd1 (fun _ _ => List.mem_finRange _) ?_
        intro x hx y hy hxy
        have hx' : x.val < m := by
          have := (List.mem_filter.mp hx).2; simp at this; exact this
        have hy' : y.val < m := by
          have := (List.mem_filter.mp hy).2; simp at this; exact this
        simp only [dite_eq_left, hx', hy'] at hxy
        exact Fin.ext (Fin.mk.inj hxy)
    have h21 : (List.finRange m).length ≤
        ((List.finRange n).filter (fun i => decide (i.val < m))).length := by
      refine Subset.length_le_of_inj_on_list (List.finRange m) _
        (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩)
        (List.nodup_finRange m) ?_ ?_
      · intro x _
        exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [x.isLt]⟩
      · intro x _ y _ hxy
        exact Fin.ext (Fin.mk.inj hxy)
    omega
  rw [hmap, List.length_finRange]

theorem finRange_val_sorted (n : Nat) :
    (List.finRange n).Pairwise (fun a b => a.val < b.val) := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro b hb
      rw [List.mem_map] at hb
      obtain ⟨c, _, rfl⟩ := hb
      exact Nat.zero_lt_succ c.val
    · rw [List.pairwise_map]
      exact ih.imp (fun h => Nat.succ_lt_succ h)

/-- Helper: in a strictly increasing list, `take k` consists of all elements `≤` the `(k-1)`-th. -/
theorem take_lt_of_pairwise {n : Nat} (l : List (Fin n)) (k : Nat)
    (hsorted : l.Pairwise (fun a b => a.val < b.val))
    (hk : 1 ≤ k) (hlen : k ≤ l.length) :
    ∃ m : Fin n, m ∈ l.take k ∧
      (∀ x ∈ l.take k, x.val ≤ m.val) ∧
      (∀ x ∈ l, x.val ≤ m.val -> x ∈ l.take k) := by
  induction l generalizing k with
  | nil => simp at hlen; omega
  | cons a tl ih =>
    have ⟨hhead, htl⟩ := List.pairwise_cons.mp hsorted
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨a, by simp, ?_, ?_⟩
        · intro x hx
          simp at hx
          subst hx
          exact Nat.le_refl _
        · intro x hx hle
          cases hx with
          | head => simp
          | tail _ hxt =>
            have hlt := hhead x hxt
            omega
      | succ k'' =>
        simp only [List.length_cons] at hlen
        obtain ⟨m, hm_in, hm_max, hm_all⟩ := ih (k'' + 1) htl (by omega) (by omega)
        refine ⟨m, by simp [hm_in], ?_, ?_⟩
        · intro x hx
          simp only [List.take_succ_cons, List.mem_cons] at hx
          cases hx with
          | inl hxa =>
            subst hxa
            have hmt : m ∈ tl := List.mem_of_mem_take hm_in
            exact Nat.le_of_lt (hhead m hmt)
          | inr hxt => exact hm_max x hxt
        · intro x hx hle
          simp only [List.take_succ_cons, List.mem_cons]
          cases hx with
          | head => left; rfl
          | tail _ hxt => right; exact hm_all x hxt hle

/-- Lemma 36 of Bhyravarapu et al. (2021/2024): `P(n, k) ≤ k + 1` for `n ≥ 2k + 1` (and `k ≥ 1`). -/
theorem lemma36_partial_upper {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ∃ c : KVertex n k -> Nat, IsPartialCFON n k (k + 1) c := by
  -- Color X by (maxIdx X + 2 - k) if all elements of X are < 2k, else 0.
  let inPrefix : Subset n -> Bool :=
    fun s => (List.finRange n).all (fun i => !s i || decide (i.val < 2 * k))
  let c : KVertex n k -> Nat := fun X =>
    if inPrefix X.1 then
      maxIdxAux X.1 (2 * k) + 2 - k
    else 0
  have inPrefix_iff : ∀ s : Subset n,
      inPrefix s = true ↔ ∀ i : Fin n, s i = true -> i.val < 2 * k := by
    intro s
    unfold inPrefix
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      have := h i (List.mem_finRange i)
      simp [hi] at this
      exact this
    · intro h i _
      cases hsi : s i
      · simp
      · simp [h i hsi]
  have max_ge_pred : ∀ X : KVertex n k, inPrefix X.1 = true ->
      k - 1 ≤ maxIdxAux X.1 (2 * k) ∧ maxIdxAux X.1 (2 * k) < 2 * k := by
    intro X hpre
    have hall := (inPrefix_iff X.1).mp hpre
    obtain ⟨x0, hx0⟩ := Subset.exists_mem_of_card_pos (by rw [X.2]; omega)
    obtain ⟨hmn, hlt, _, hmax⟩ := maxIdxAux_mem X.1 (2 * k) ⟨x0, hall x0 hx0, hx0⟩
    refine ⟨?_, hlt⟩
    -- X is a subset of {i : Fin n | i.val < maxIdxAux X.1 (2 * k) + 1}
    let prefixS : Subset n := fun i => decide (i.val < maxIdxAux X.1 (2 * k) + 1)
    have hsub : Subset.Sub X.1 prefixS := by
      intro i hi
      have hle := hmax i (hall i hi) hi
      simp [prefixS]; omega
    have hcard_le : Subset.card X.1 ≤ Subset.card prefixS := Subset.card_le_of_sub hsub
    have hcard_pre : Subset.card prefixS = maxIdxAux X.1 (2 * k) + 1 := by
      unfold Subset.card prefixS
      rw [← Subset.length_filter_eq_countP]
      exact length_finRangeLt (by omega)
    rw [X.2, hcard_pre] at hcard_le
    omega
  refine ⟨c, ?_, ?_⟩
  · -- Palette bound c X ≤ k + 1
    intro X
    dsimp only [c]
    cases hpre : inPrefix X.1
    · simp
    · simp only [↓reduceIte]
      have ⟨_, hlt⟩ := max_ge_pred X hpre
      omega
  · -- Unique witness for every X : KVertex n k
    intro X
    let Rlist : List (Fin n) := (finRangeLt n (2 * k)).filter (fun i => !X.1 i)
    have hR_nodup : Rlist.Nodup := ((List.nodup_finRange n).filter _).filter _
    have hR_sorted : Rlist.Pairwise (fun a b => a.val < b.val) :=
      ((finRange_val_sorted n).filter _).filter _
    have hR_len : k ≤ Rlist.length := by
      let P : Subset n := fun i => decide (i.val < 2 * k)
      have hP_card : Subset.card P = 2 * k := by
        unfold Subset.card P
        rw [← Subset.length_filter_eq_countP]
        exact length_finRangeLt (by omega)
      have hR_card : Rlist.length = Subset.card (Subset.sdiff P X.1) := by
        unfold Rlist finRangeLt Subset.card Subset.sdiff P
        rw [List.filter_filter, Subset.length_filter_eq_countP]
        congr 1
        funext i
        exact Bool.and_comm (!X.1 i) (decide (i.val < 2 * k))
      have hsd := Subset.card_sdiff_add_card_inter P X.1
      have hinter_le : Subset.card (Subset.inter P X.1) ≤ Subset.card X.1 :=
        Subset.card_le_of_sub (fun i hi => by simp [Subset.inter] at hi; exact hi.2)
      rw [X.2] at hinter_le
      omega
    obtain ⟨m, hm_in, hm_max, hm_all⟩ := take_lt_of_pairwise Rlist k hR_sorted hk hR_len
    let Ylist := Rlist.take k
    have hY_nodup : Ylist.Nodup := hR_nodup.take
    have hY_len : Ylist.length = k := List.length_take_of_le hR_len
    let Ys : Subset n := listToSubset Ylist
    have hY_card : Subset.card Ys = k := by
      rw [card_listToSubset Ylist hY_nodup, hY_len]
    let Y : KVertex n k := ⟨Ys, hY_card⟩
    have hY_in_R : ∀ i : Fin n, Ys i = true -> i.val < 2 * k ∧ X.1 i = false := by
      intro i hi
      simp only [Ys, listToSubset, decide_eq_true_eq] at hi
      have hmemR : i ∈ Rlist := List.mem_of_mem_take hi
      have ⟨h1, h2⟩ := List.mem_filter.mp hmemR
      have ⟨_, hlt⟩ := List.mem_filter.mp h1
      simp only [decide_eq_true_eq, Bool.not_eq_true'] at hlt h2
      exact ⟨hlt, h2⟩
    have hY_pre : inPrefix Ys = true :=
      (inPrefix_iff Ys).mpr (fun i hi => (hY_in_R i hi).1)
    have hY_disj : KAdj X Y := by
      intro i hiX
      show Ys i = false
      cases hYi : Ys i
      · rfl
      · have := (hY_in_R i hYi).2
        rw [hiX] at this
        cases this
    have hY_max : maxIdxAux Ys (2 * k) = m.val := by
      have hmY : Ys m = true := by simp [Ys, listToSubset, Ylist, hm_in]
      have hm_lt : m.val < 2 * k := (hY_in_R m hmY).1
      obtain ⟨h1, _, h3, h4⟩ := maxIdxAux_mem Ys (2 * k) ⟨m, hm_lt, hmY⟩
      have hle1 : m.val ≤ maxIdxAux Ys (2 * k) := h4 m hm_lt hmY
      have hle2 : maxIdxAux Ys (2 * k) ≤ m.val := by
        have hmemY : ⟨maxIdxAux Ys (2 * k), h1⟩ ∈ Ylist := by
          simp only [Ys, listToSubset, decide_eq_true_eq] at h3
          exact h3
        exact hm_max ⟨maxIdxAux Ys (2 * k), h1⟩ hmemY
      omega
    have ⟨hY_ge, hY_lt⟩ := max_ge_pred Y hY_pre
    have hY_ge' : k - 1 ≤ maxIdxAux Ys (2 * k) := hY_ge
    have hY_lt' : maxIdxAux Ys (2 * k) < 2 * k := hY_lt
    let col := maxIdxAux Ys (2 * k) + 2 - k
    refine ⟨col, by omega, by omega, Y, hY_disj, ?_, ?_⟩
    · dsimp only [c, Y]
      simp [hY_pre, col]
    · intro Z hXZ hcZ
      dsimp only [c] at hcZ
      cases hZpre : inPrefix Z.1
      · simp [hZpre] at hcZ
        omega
      · simp only [hZpre, ↓reduceIte] at hcZ
        have ⟨hZ_ge, _⟩ := max_ge_pred Z hZpre
        have hZmax_eq : maxIdxAux Z.1 (2 * k) = m.val := by
          have : col = maxIdxAux Ys (2 * k) + 2 - k := rfl
          omega
        -- Show every element of Z is in Ylist (hence Sub Z.1 Ys)
        have hsub : Subset.Sub Z.1 Ys := by
          intro i hiZ
          have hi_lt : i.val < 2 * k := (inPrefix_iff Z.1).mp hZpre i hiZ
          have hi_notX : X.1 i = false := Subset.disj_symm hXZ i hiZ
          have hi_R : i ∈ Rlist := by
            refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, ?_⟩
            · simp [hi_lt]
            · simp [hi_notX]
          obtain ⟨_, _, _, hZmax⟩ := maxIdxAux_mem Z.1 (2 * k) ⟨i, hi_lt, hiZ⟩
          have hi_le : i.val ≤ m.val := by
            rw [← hZmax_eq]
            exact hZmax i hi_lt hiZ
          have hi_Y : i ∈ Ylist := hm_all i hi_R hi_le
          simp [Ys, listToSubset, hi_Y]
        have hcard_le : Subset.card Ys ≤ Subset.card Z.1 := by rw [hY_card, Z.2]; exact Nat.le_refl k
        exact Subtype.ext (Subset.eq_of_sub_of_card_le hsub hcard_le)

theorem full_upper_k_plus_2 {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ∃ c : KVertex n k -> Nat, IsFullCFON n k (k + 2) c := by
  obtain ⟨c, hc⟩ := lemma36_partial_upper hk hn
  exact full_of_partial_succ hc

end KneserCFON
