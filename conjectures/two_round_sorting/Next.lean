import conjectures.two_round_sorting.Second

/-!
Colourings of the places `0, 1, …, n - 1`. `up c j x` is the next place after `x` with the same colour in `c j`,
`dn c j x` the last one before.
-/

namespace TwoRound

open Finset

variable {n r N : ℕ}

/-- `y` is the next place after `x` with the same colour. -/
def IsNext (c : Fin n → Fin N) (x y : Fin n) : Prop := x < y ∧ c x = c y ∧ ∀ z, x < z → z < y → c z ≠ c x

noncomputable def up (c : Fin r → Fin n → Fin N) (j : Fin r) (x : Fin n) : Option (Fin n) :=
  open Classical in if h : ∃ y, IsNext (c j) x y then some h.choose else none

noncomputable def dn (c : Fin r → Fin n → Fin N) (j : Fin r) (x : Fin n) : Option (Fin n) :=
  open Classical in if h : ∃ y, IsNext (c j) y x then some h.choose else none

lemma IsNext.right_unique {c : Fin n → Fin N} {x y z : Fin n} (h : IsNext c x y) (h' : IsNext c x z) : y = z := by
  rcases lt_trichotomy y z with h1 | h1 | h1
  · exact absurd h.2.1.symm (h'.2.2 y h.1 h1)
  · exact h1
  · exact absurd h'.2.1.symm (h.2.2 z h'.1 h1)

lemma IsNext.left_unique {c : Fin n → Fin N} {x y z : Fin n} (h : IsNext c x z) (h' : IsNext c y z) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd (h'.2.1.trans h.2.1.symm) (h.2.2 y h1 h'.1)
  · exact h1
  · exact absurd (h.2.1.trans h'.2.1.symm) (h'.2.2 x h1 h.1)

lemma up_eq {c : Fin r → Fin n → Fin N} {j : Fin r} {x y : Fin n} : up c j x = some y ↔ IsNext (c j) x y := by
  classical
  unfold up
  split_ifs with h
  · constructor
    · intro h'; rw [← Option.some_injective _ h']; exact h.choose_spec
    · intro h'; rw [h.choose_spec.right_unique h']
  · simp only [false_iff]
    exact fun h' => h ⟨y, h'⟩

lemma dn_eq {c : Fin r → Fin n → Fin N} {j : Fin r} {x y : Fin n} : dn c j x = some y ↔ IsNext (c j) y x := by
  classical
  unfold dn
  split_ifs with h
  · constructor
    · intro h'; rw [← Option.some_injective _ h']; exact h.choose_spec
    · intro h'; rw [h.choose_spec.left_unique h']
  · simp only [false_iff]
    exact fun h' => h ⟨y, h'⟩

lemma up_inj (c : Fin r → Fin n → Fin N) : Inj (up c) := fun _ _ _ _ h h' =>
  (up_eq.mp h).left_unique (up_eq.mp h')

lemma dn_inj (c : Fin r → Fin n → Fin N) : Inj (dn c) := fun _ _ _ _ h h' =>
  (dn_eq.mp h).right_unique (dn_eq.mp h')

/-- A place that is not the last of its colour has a next one. -/
lemma exists_next {c : Fin n → Fin N} {x y : Fin n} (h : x < y) (hc : c x = c y) : ∃ z, IsNext c x z ∧ z ≤ y := by
  classical
  set S : Finset (Fin n) := {z | x < z ∧ c x = c z} with hS
  have hy : y ∈ S := by simp [hS, h, hc]
  have h1 := S.min'_mem ⟨y, hy⟩
  simp only [hS, mem_filter, mem_univ, true_and] at h1
  refine ⟨S.min' ⟨y, hy⟩, ⟨h1.1, h1.2, fun z h2 h3 h4 => ?_⟩, S.min'_le y hy⟩
  exact absurd (S.min'_le z (by simp [hS, h2, h4])) (not_le.mpr h3)

lemma exists_prev {c : Fin n → Fin N} {x y : Fin n} (h : x < y) (hc : c x = c y) : ∃ z, IsNext c z y ∧ x ≤ z := by
  classical
  set S : Finset (Fin n) := {z | z < y ∧ c z = c y} with hS
  have hx : x ∈ S := by simp [hS, h, hc]
  have h1 := S.max'_mem ⟨x, hx⟩
  simp only [hS, mem_filter, mem_univ, true_and] at h1
  refine ⟨S.max' ⟨x, hx⟩, ⟨h1.1, h1.2, fun z h2 h3 h4 => ?_⟩, S.le_max' x hx⟩
  exact absurd (S.le_max' z (by simp [hS, h3, h4, h1.2])) (not_le.mpr h2)

/-- Small sets have few repeated colours. -/
def FewRepeats (c : Fin r → Fin n → Fin N) (E : ℕ) : Prop :=
  ∀ V : Finset (Fin n), #V ≤ E → r * #V ≤ ∑ j, #(V.image (c j)) + 6 * #V

lemma sparse_of {c : Fin r → Fin n → Fin N} {E : ℕ} (hc : FewRepeats c E) {s : Fin r → Fin n → Option (Fin n)}
    (h : ∀ (V : Finset (Fin n)) (j : Fin r), ∀ k ∈ V.image (c j), ∃ x ∈ V, c j x = k ∧ ∀ z ∈ V, s j x ≠ some z) :
    Sparse s E := by
  classical
  intro V hV
  have h1 := hc V hV
  have h2 : ∀ j, #{y ∈ V | ∃ z ∈ V, s j y = some z} + #(V.image (c j)) ≤ #V := by
    intro j
    have h3 : #(V.image (c j)) ≤ #{y ∈ V | ¬ ∃ z ∈ V, s j y = some z} := by
      have : V.image (c j) ⊆ ({y ∈ V | ¬ ∃ z ∈ V, s j y = some z}).image (c j) := by
        intro k hk
        obtain ⟨x, hx, hxk, hx'⟩ := h V j k hk
        refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, hxk⟩
        rintro ⟨z, hz, hz'⟩; exact hx' z hz hz'
      exact (card_le_card this).trans card_image_le
    have h4 := card_filter_add_card_filter_not (s := V) (fun y => ∃ z ∈ V, s j y = some z)
    omega
  have h5 : #{e : Fin r × Fin n | e.2 ∈ V ∧ ∃ z ∈ V, s e.1 e.2 = some z} =
      ∑ j, #{y ∈ V | ∃ z ∈ V, s j y = some z} := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter]
    congr 1
    ext y; simp
  rw [h5]
  have h6 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin r))) => h2 j
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h6
  omega

lemma up_sparse {c : Fin r → Fin n → Fin N} {E : ℕ} (hc : FewRepeats c E) : Sparse (up c) E := by
  classical
  refine sparse_of hc fun V j k hk => ?_
  obtain ⟨x0, hx0, hk0⟩ := mem_image.mp hk
  set S : Finset (Fin n) := {x ∈ V | c j x = k} with hS
  have hne : S.Nonempty := ⟨x0, by simp [hS, hx0, hk0]⟩
  have h1 := S.max'_mem hne
  simp only [hS, mem_filter] at h1
  refine ⟨S.max' hne, h1.1, h1.2, fun z hz h => ?_⟩
  have h2 := up_eq.mp h
  exact absurd (S.le_max' z (by simp [hS, hz, ← h2.2.1, h1.2])) (not_le.mpr h2.1)

lemma dn_sparse {c : Fin r → Fin n → Fin N} {E : ℕ} (hc : FewRepeats c E) : Sparse (dn c) E := by
  classical
  refine sparse_of hc fun V j k hk => ?_
  obtain ⟨x0, hx0, hk0⟩ := mem_image.mp hk
  set S : Finset (Fin n) := {x ∈ V | c j x = k} with hS
  have hne : S.Nonempty := ⟨x0, by simp [hS, hx0, hk0]⟩
  have h1 := S.min'_mem hne
  simp only [hS, mem_filter] at h1
  refine ⟨S.min' hne, h1.1, h1.2, fun z hz h => ?_⟩
  have h2 := dn_eq.mp h
  exact absurd (S.min'_le z (by simp [hS, hz, h2.2.1, h1.2])) (not_le.mpr h2.1)

/-- The total of the gaps in one colouring. -/
lemma gap_sum {s : Fin r → Fin n → Option (Fin n)} (c : Fin n → Fin N) (j : Fin r)
    (lo hi : Fin n → Fin n)
    (h1 : ∀ y x, s j y = some x → |(x : ℤ) - y| = hi y - lo y ∧ lo y < hi y)
    (h2 : ∀ y y' x x' t, s j y = some x → s j y' = some x' → c y = c y' →
      lo y ≤ t → t < hi y → lo y' ≤ t → t < hi y' → y = y')
    (h3 : ∀ y y', s j y = none → s j y' = none → c y = c y' → y = y') :
    ∑ y, gap s j y ≤ 2 * N * n := by
  classical
  have e0 : ∑ y, gap s j y = ∑ y with (s j y).isSome, gap s j y + ∑ y with ¬ (s j y).isSome, gap s j y :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have a1 : ∑ y with (s j y).isSome, gap s j y ≤ N * n := by
    have b1 : ∀ y ∈ ({y | (s j y).isSome} : Finset (Fin n)), gap s j y = #(Ico (lo y) (hi y)) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hy
      have := h1 y x hx
      simp only [gap, hx, this.1, Fin.card_Ico]
      have := Fin.lt_def.mp this.2
      omega
    rw [sum_congr rfl b1]
    have b2 : ∑ y with (s j y).isSome, #(Ico (lo y) (hi y)) =
        #(({y | (s j y).isSome} : Finset (Fin n)).sigma fun y => Ico (lo y) (hi y)) := (card_sigma _ _).symm
    have b3 : #(({y | (s j y).isSome} : Finset (Fin n)).sigma fun y => Ico (lo y) (hi y)) ≤
        #(univ : Finset (Fin N × Fin n)) := by
      refine card_le_card_of_injOn (fun p => (c p.1, p.2)) (fun _ _ => mem_univ _) ?_
      rintro ⟨y, t⟩ hy ⟨y', t'⟩ hy' h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, mem_Ico,
        Prod.mk.injEq] at hy hy' h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hy.1
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hy'.1
      obtain ⟨h, rfl⟩ := h
      have := h2 y y' x x' t hx hx' h hy.2.1 hy.2.2 hy'.2.1 hy'.2.2
      subst this; rfl
    have b4 : #(univ : Finset (Fin N × Fin n)) = N * n := by simp
    rw [b4, ← b2] at b3
    exact_mod_cast b3
  have a2 : ∑ y with ¬ (s j y).isSome, gap s j y ≤ N * n := by
    have b1 : ∀ y ∈ ({y | ¬ (s j y).isSome} : Finset (Fin n)), gap s j y = n := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, Option.not_isSome_iff_eq_none] at hy
      simp [gap, hy]
    rw [sum_congr rfl b1, sum_const, nsmul_eq_mul]
    have b2 : #({y | ¬ (s j y).isSome} : Finset (Fin n)) ≤ #(univ : Finset (Fin N)) := by
      refine card_le_card_of_injOn c (fun _ _ => mem_univ _) ?_
      intro y hy y' hy' h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Option.not_isSome_iff_eq_none] at hy hy'
      exact h3 y y' hy hy' h
    rw [card_univ, Fintype.card_fin] at b2
    have : ((#({y | ¬ (s j y).isSome} : Finset (Fin n)) : ℕ) : ℤ) ≤ N := by exact_mod_cast b2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [e0]; linarith

lemma up_gap (c : Fin r → Fin n → Fin N) (j : Fin r) : ∑ y, gap (up c) j y ≤ 2 * N * n := by
  classical
  refine gap_sum (c j) j id (fun y => (up c j y).getD y) ?_ ?_ ?_
  · intro y x h
    have h1 := (up_eq.mp h).1
    simp only [h, Option.getD_some, id]
    refine ⟨abs_of_pos ?_, h1⟩
    have := Fin.lt_def.mp h1; omega
  · intro y y' x x' t h h' hc a1 a2 a3 a4
    simp only [h, h', Option.getD_some, id] at a1 a2 a3 a4
    have k := up_eq.mp h
    have k' := up_eq.mp h'
    rcases lt_trichotomy y y' with h1 | h1 | h1
    · exact absurd hc.symm (k.2.2 y' h1 (a3.trans_lt a2))
    · exact h1
    · exact absurd hc (k'.2.2 y h1 (a1.trans_lt a4))
  · intro y y' h h' hc
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · obtain ⟨z, hz, _⟩ := exists_next h1 hc
      rw [up_eq.mpr hz] at h; simp at h
    · obtain ⟨z, hz, _⟩ := exists_next h1 hc.symm
      rw [up_eq.mpr hz] at h'; simp at h'

lemma dn_gap (c : Fin r → Fin n → Fin N) (j : Fin r) : ∑ y, gap (dn c) j y ≤ 2 * N * n := by
  classical
  refine gap_sum (c j) j (fun y => (dn c j y).getD y) id ?_ ?_ ?_
  · intro y x h
    have h1 := (dn_eq.mp h).1
    simp only [h, Option.getD_some, id]
    refine ⟨?_, h1⟩
    have := Fin.lt_def.mp h1
    rw [abs_of_neg (by omega)]; ring
  · intro y y' x x' t h h' hc a1 a2 a3 a4
    simp only [h, h', Option.getD_some, id] at a1 a2 a3 a4
    have k := dn_eq.mp h
    have k' := dn_eq.mp h'
    rcases lt_trichotomy y y' with h1 | h1 | h1
    · exact absurd (hc.trans k'.2.1.symm) (k'.2.2 y (a3.trans_lt a2) h1)
    · exact h1
    · exact absurd (hc.symm.trans k.2.1.symm) (k.2.2 y' (a1.trans_lt a4) h1)
  · intro y y' h h' hc
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · obtain ⟨z, hz, _⟩ := exists_prev h1 hc
      rw [dn_eq.mpr hz] at h'; simp at h'
    · obtain ⟨z, hz, _⟩ := exists_prev h1 hc.symm
      rw [dn_eq.mpr hz] at h; simp at h

/-- One step known after round one from the colourings. -/
def CStep (c : Fin r → Fin n → Fin N) (a b : Fin n) : Prop := a < b ∧ ∃ j, c j a = c j b

lemma up_path {c : Fin r → Fin n → Fin N} (i : ℕ) (u x : Fin n) (h : W (up c) i u x ≠ 0) :
    Relation.ReflTransGen (CStep c) u x := by
  induction i generalizing x with
  | zero =>
    simp only [W, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    subst h; exact .refl
  | succ i ih =>
    simp only [W] at h
    obtain ⟨j, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with h1
    · have h2 := up_eq.mp h1
      exact (ih y h).tail ⟨h2.1, j, h2.2.1⟩
    · exact absurd rfl h

lemma dn_path {c : Fin r → Fin n → Fin N} (i : ℕ) (u x : Fin n) (h : W (dn c) i u x ≠ 0) :
    Relation.ReflTransGen (CStep c) x u := by
  induction i generalizing x with
  | zero =>
    simp only [W, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    subst h; exact .refl
  | succ i ih =>
    simp only [W] at h
    obtain ⟨j, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with h1
    · have h2 := dn_eq.mp h1
      exact .head ⟨h2.1, j, h2.2.1⟩ (ih y h)
    · exact absurd rfl h

end TwoRound
