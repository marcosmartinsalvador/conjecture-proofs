import conjectures.stanley_lmn_scd.QStrict

/-!
# Levels of the cube `{0,...,v}^f`, shadows, slices
-/

namespace StanleyLmn

open Finset

/-- all `w ∈ {0,...,v}^f` with sum `k` -/
def cube (v f : ℕ) (k : ℤ) : Finset (Fin f → ℕ) :=
  (Fintype.piFinset fun _ => range (v + 1)).filter fun w => ((∑ a, w a : ℕ) : ℤ) = k

theorem mem_cube {v f : ℕ} {k : ℤ} {w : Fin f → ℕ} :
    w ∈ cube v f k ↔ (∀ a, w a ≤ v) ∧ ((∑ a, w a : ℕ) : ℤ) = k := by
  simp [cube, Fintype.mem_piFinset]

/-- upper shadow in the cube (level `k + 1`) -/
def upC (v f : ℕ) (k : ℤ) (S : Finset (Fin f → ℕ)) : Finset (Fin f → ℕ) :=
  (cube v f (k + 1)).filter fun x => ∃ y ∈ S, y ≤ x

/-- slice by the first coordinate -/
def sl {f : ℕ} (S : Finset (Fin (f + 1) → ℕ)) (j : ℕ) : Finset (Fin f → ℕ) :=
  (S.filter fun w => w 0 = j).image Fin.tail

theorem mem_sl {f : ℕ} {S : Finset (Fin (f + 1) → ℕ)} {j : ℕ} {w : Fin f → ℕ} :
    w ∈ sl S j ↔ (Fin.cons j w : Fin (f + 1) → ℕ) ∈ S := by
  simp only [sl, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    rw [← h0, Fin.cons_self_tail]; exact hx
  · intro h
    exact ⟨_, ⟨h, by simp⟩, by simp⟩

theorem card_sl {f : ℕ} (S : Finset (Fin (f + 1) → ℕ)) (j : ℕ) :
    #(sl S j) = #(S.filter fun w => w 0 = j) := by
  apply card_image_of_injOn
  intro x hx y hy h
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hx.2, hy.2, h]

theorem card_eq_sum_sl {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) : #S = ∑ j ∈ range (v + 1), #(sl S j) := by
  rw [card_eq_sum_card_fiberwise (f := fun w => w 0) (t := range (v + 1))]
  · exact sum_congr rfl fun j _ => (card_sl S j).symm
  · intro w hw
    have := (mem_cube.1 (hS hw)).1 0
    simpa [Nat.lt_succ_iff] using this

theorem sl_cube (v f : ℕ) (k : ℤ) {j : ℕ} (hj : j ≤ v) :
    sl (cube v (f + 1) k) j = cube v f (k - j) := by
  ext w
  rw [mem_sl, mem_cube, mem_cube, Fin.sum_univ_succ]
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  push_cast
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨hj, h1⟩, by linarith⟩

theorem sl_mono {f : ℕ} {S T : Finset (Fin (f + 1) → ℕ)} (h : S ⊆ T) (j : ℕ) : sl S j ⊆ sl T j := by
  intro w hw; rw [mem_sl] at hw ⊢; exact h hw

theorem card_cube (v f : ℕ) (k : ℤ) : (#(cube v f k) : ℝ) = Q v f k := by
  induction f generalizing k with
  | zero =>
    rw [Q_zero]
    split_ifs with h
    · subst h
      have : cube v 0 0 = {fun a => a.elim0} := by
        ext w
        rw [mem_cube, mem_singleton]
        simp [funext_iff]
      rw [this]; simp
    · have : cube v 0 k = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_cube] at hw
        simp at hw
        exact h hw.symm
      rw [this]; simp
  | succ f ih =>
    rw [card_eq_sum_sl (v := v) Subset.rfl, Q_succ]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [sl_cube v f k (by rw [mem_range] at hj; omega), ih]

theorem upC_subset (v f : ℕ) (k : ℤ) (S : Finset (Fin f → ℕ)) : upC v f k S ⊆ cube v f (k + 1) :=
  filter_subset _ _

theorem upC_mono {v f : ℕ} {k : ℤ} {S T : Finset (Fin f → ℕ)} (h : S ⊆ T) :
    upC v f k S ⊆ upC v f k T := by
  intro x hx
  simp only [upC, mem_filter] at hx ⊢
  obtain ⟨hx, y, hy, hyx⟩ := hx
  exact ⟨hx, y, h hy, hyx⟩

theorem up_sl_subset {v f : ℕ} {k : ℤ} (S : Finset (Fin (f + 1) → ℕ)) {j : ℕ} (hj : j ≤ v) :
    upC v f (k - j) (sl S j) ⊆ sl (upC v (f + 1) k S) j := by
  intro w hw
  simp only [upC, mem_filter] at hw
  obtain ⟨hw, y, hy, hyw⟩ := hw
  rw [mem_sl] at hy ⊢
  simp only [upC, mem_filter]
  refine ⟨?_, _, hy, ?_⟩
  · have : w ∈ sl (cube v (f + 1) (k + 1)) j := by
      rw [sl_cube v f _ hj]; convert hw using 1; ring
    exact mem_sl.1 this
  · exact Fin.cons_le_cons.2 ⟨le_rfl, hyw⟩

theorem sl_subset_sl_succ {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j + 1 ≤ v) :
    sl S j ⊆ sl (upC v (f + 1) k S) (j + 1) := by
  intro w hw
  have h1 := sl_mono hS j hw
  rw [sl_cube v f k (by omega)] at h1
  rw [mem_sl] at hw ⊢
  simp only [upC, mem_filter]
  refine ⟨?_, _, hw, ?_⟩
  · have : w ∈ sl (cube v (f + 1) (k + 1)) (j + 1) := by
      rw [sl_cube v f _ hj]; convert h1 using 1; push_cast; ring
    exact mem_sl.1 this
  · exact Fin.cons_le_cons.2 ⟨Nat.le_succ j, le_rfl⟩

/-! ## Transport weights -/

/-- weight that stays in slice `j` (times `Q (k) * Q (k+1)`) -/
noncomputable def al (v f : ℕ) (k : ℤ) (j : ℕ) : ℝ :=
  Q v f (k + 1) * ∑ a ∈ Ico j (v + 1), Q v f (k - a) + Q v f (k - v) * ∑ a ∈ range j, Q v f (k - a)

/-- weight that moves from slice `j` to slice `j + 1` (times `Q (k) * Q (k+1)`) -/
noncomputable def be (v f : ℕ) (k : ℤ) (j : ℕ) : ℝ :=
  ∑ a ∈ range (j + 1), ∑ b ∈ Ico (j + 1) (v + 1),
    (Q v f (k - a) * Q v f (k + 1 - b) - Q v f (k + 1 - a) * Q v f (k - b))

theorem al_nonneg (v f : ℕ) (k : ℤ) (j : ℕ) : 0 ≤ al v f k j := by
  unfold al
  exact add_nonneg (mul_nonneg (Q_nonneg _ _ _) (sum_nonneg fun _ _ => Q_nonneg _ _ _))
    (mul_nonneg (Q_nonneg _ _ _) (sum_nonneg fun _ _ => Q_nonneg _ _ _))

theorem be_term_nonneg (v f : ℕ) (k : ℤ) {a b : ℕ} (hab : a < b) :
    0 ≤ Q v f (k - a) * Q v f (k + 1 - b) - Q v f (k + 1 - a) * Q v f (k - b) := by
  have := Q_lc v f (a := k + 1 - b) (s := k - a) (by omega)
  have e1 : k + 1 - (b : ℤ) - 1 = k - b := by ring
  have e2 : k - (a : ℤ) + 1 = k + 1 - a := by ring
  rw [e1, e2] at this
  linarith

theorem be_nonneg (v f : ℕ) (k : ℤ) (j : ℕ) : 0 ≤ be v f k j := by
  refine sum_nonneg fun a ha => sum_nonneg fun b hb => be_term_nonneg v f k ?_
  rw [mem_range] at ha; rw [mem_Ico] at hb; omega

theorem al_add_be (v f : ℕ) (k : ℤ) {j : ℕ} (hj : j ≤ v) :
    al v f k j + be v f k j = Q v f (k - j) * Q v (f + 1) (k + 1) := by
  have hs : ∀ g : ℕ → ℝ, ∑ a ∈ range (v + 1), g a
      = ∑ a ∈ range (j + 1), g a + ∑ b ∈ Ico (j + 1) (v + 1), g b := fun g =>
    (sum_range_add_sum_Ico g (by omega)).symm
  have hs' : ∀ g : ℕ → ℝ, ∑ a ∈ range (v + 1), g a
      = ∑ a ∈ range j, g a + ∑ b ∈ Ico j (v + 1), g b := fun g =>
    (sum_range_add_sum_Ico g (by omega)).symm
  have hbe : be v f k j = (∑ a ∈ range (j + 1), Q v f (k - a)) * Q v (f + 1) (k + 1)
      - (∑ a ∈ range (j + 1), Q v f (k + 1 - a)) * Q v (f + 1) k := by
    unfold be
    simp only [sum_sub_distrib, ← mul_sum, ← sum_mul]
    rw [Q_succ v f (k + 1), Q_succ v f k, hs (fun a => Q v f (k + 1 - a)), hs (fun a => Q v f (k - a))]
    ring
  have h1 : ∑ a ∈ range (j + 1), Q v f (k + 1 - a)
      = Q v f (k + 1) + ∑ a ∈ range j, Q v f (k - a) := by
    rw [sum_range_succ']
    have : ∀ i ∈ range j, Q v f (k + 1 - ((i + 1 : ℕ) : ℤ)) = Q v f (k - i) := by
      intro i _; congr 1; push_cast; ring
    rw [sum_congr rfl this]
    simp [add_comm]
  have h2 : ∑ a ∈ range (j + 1), Q v f (k - a) = ∑ a ∈ range j, Q v f (k - a) + Q v f (k - j) :=
    sum_range_succ _ _
  have h3 := Q_diff v f k
  have h4 : Q v (f + 1) k = ∑ a ∈ range j, Q v f (k - a) + ∑ b ∈ Ico j (v + 1), Q v f (k - b) := by
    rw [Q_succ, hs']
  rw [hbe, h1, h2, al]
  set P := ∑ a ∈ range j, Q v f (k - a)
  set P' := ∑ b ∈ Ico j (v + 1), Q v f (k - b)
  have h5 : Q v (f + 1) (k + 1) = P + P' + Q v f (k + 1) - Q v f (k - v) := by linarith
  rw [h5, h4]; ring

theorem al_zero (v f : ℕ) (k : ℤ) : al v f k 0 = Q v f (k + 1) * Q v (f + 1) k := by
  unfold al; rw [Q_succ]; simp

theorem al_succ_add_be (v f : ℕ) (k : ℤ) {j : ℕ} (hj : j + 1 ≤ v) :
    al v f k (j + 1) + be v f k j = Q v f (k + 1 - ((j + 1 : ℕ) : ℤ)) * Q v (f + 1) k := by
  have h1 := al_add_be v f k (j := j) (by omega)
  have h2 : al v f k (j + 1) - al v f k j = (Q v f (k - v) - Q v f (k + 1)) * Q v f (k - j) := by
    unfold al
    rw [sum_range_succ, sum_eq_sum_Ico_succ_bot (show j < v + 1 by omega) (fun a : ℕ => Q v f (k - a))]
    ring
  have h3 := Q_diff v f k
  have e : k + 1 - ((j + 1 : ℕ) : ℤ) = k - j := by push_cast; ring
  rw [e]
  linear_combination h1 + h2 + Q v f (k - j) * h3

theorem be_last (v f : ℕ) (k : ℤ) : be v f k v = 0 := by
  unfold be; simp

end StanleyLmn
