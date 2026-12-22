import conjectures.stanley_lmn_scd.CubeSet

/-!
# Normalized matching in the cube, with the exact gain
-/

namespace StanleyLmn

open Finset

/-- density of slice `j` of a set at level `k` -/
noncomputable def den (v f : ℕ) (k : ℤ) (S : Finset (Fin (f + 1) → ℕ)) (j : ℕ) : ℝ :=
  (#(sl S j) : ℝ) / Q v f (k - j)

theorem sl_card_le {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j ≤ v) : (#(sl S j) : ℝ) ≤ Q v f (k - j) := by
  rw [← card_cube, ← sl_cube v f k hj]
  exact_mod_cast card_le_card (sl_mono hS j)

theorem den_mul {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j ≤ v) :
    den v f k S j * Q v f (k - j) = #(sl S j) := by
  unfold den
  rcases eq_or_ne (Q v f (k - j)) 0 with h | h
  · have h1 := sl_card_le hS hj
    rw [h] at h1 ⊢
    have h2 : (0 : ℝ) ≤ (#(sl S j) : ℝ) := Nat.cast_nonneg _
    rw [mul_zero]; linarith
  · exact div_mul_cancel₀ _ h

theorem den_nonneg (v f : ℕ) (k : ℤ) (S : Finset (Fin (f + 1) → ℕ)) (j : ℕ) : 0 ≤ den v f k S j :=
  div_nonneg (Nat.cast_nonneg _) (Q_nonneg _ _ _)

theorem den_le_one {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j ≤ v) : den v f k S j ≤ 1 :=
  div_le_one_of_le₀ (sl_card_le hS hj) (Q_nonneg _ _ _)

/-- The exact gain identity. -/
theorem gain_identity {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) :
    (#(upC v (f + 1) k S) : ℝ) * Q v (f + 1) k - #S * Q v (f + 1) (k + 1)
      = ∑ j ∈ range (v + 1), al v f k j * (den v f (k + 1) (upC v (f + 1) k S) j - den v f k S j)
        + ∑ j ∈ range v, be v f k j * (den v f (k + 1) (upC v (f + 1) k S) (j + 1) - den v f k S j) := by
  set T := upC v (f + 1) k S with hT
  have hTs : T ⊆ cube v (f + 1) (k + 1) := upC_subset _ _ _ _
  have h1 : (#S : ℝ) * Q v (f + 1) (k + 1)
      = ∑ j ∈ range (v + 1), al v f k j * den v f k S j + ∑ j ∈ range v, be v f k j * den v f k S j := by
    have e : ∑ j ∈ range v, be v f k j * den v f k S j
        = ∑ j ∈ range (v + 1), be v f k j * den v f k S j := by
      rw [sum_range_succ, be_last, zero_mul, add_zero]
    rw [e, ← sum_add_distrib, card_eq_sum_sl hS]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [← add_mul, al_add_be v f k (by omega), ← den_mul hS (j := j) (by omega)]
    ring
  have h2 : (#T : ℝ) * Q v (f + 1) k
      = ∑ j ∈ range (v + 1), al v f k j * den v f (k + 1) T j
        + ∑ j ∈ range v, be v f k j * den v f (k + 1) T (j + 1) := by
    rw [card_eq_sum_sl hTs]
    push_cast
    rw [sum_mul, sum_range_succ', sum_range_succ' (fun j => al v f k j * den v f (k + 1) T j)]
    have e0 : (#(sl T 0) : ℝ) * Q v (f + 1) k = al v f k 0 * den v f (k + 1) T 0 := by
      rw [al_zero, ← den_mul hTs (j := 0) (by omega)]
      simp only [Nat.cast_zero, sub_zero]; ring
    have e1 : ∀ j ∈ range v, (#(sl T (j + 1)) : ℝ) * Q v (f + 1) k
        = al v f k (j + 1) * den v f (k + 1) T (j + 1) + be v f k j * den v f (k + 1) T (j + 1) := by
      intro j hj
      rw [mem_range] at hj
      rw [← add_mul, al_succ_add_be v f k (by omega), ← den_mul hTs (j := j + 1) (by omega)]
      ring
    rw [e0, sum_congr rfl e1, sum_add_distrib]
    ring
  rw [h1, h2]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- Normalized matching for all levels of the cube. -/
def Nmp (f : ℕ) : Prop := ∀ (v : ℕ) (k : ℤ) (S : Finset (Fin f → ℕ)), S ⊆ cube v f k →
  (#S : ℝ) * Q v f (k + 1) ≤ #(upC v f k S) * Q v f k

theorem den_succ_ge {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j + 1 ≤ v) :
    den v f k S j ≤ den v f (k + 1) (upC v (f + 1) k S) (j + 1) := by
  unfold den
  have e : k + 1 - ((j + 1 : ℕ) : ℤ) = k - j := by push_cast; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (Q_nonneg _ _ _)
  exact_mod_cast card_le_card (sl_subset_sl_succ hS hj)

theorem al_eq_zero {v f : ℕ} {k : ℤ} {j : ℕ} (hj : j ≤ v) (h : Q v f (k + 1 - j) = 0) :
    al v f k j = 0 := by
  have h1 := al_nonneg v f k j
  rcases j with _ | j
  · rw [al_zero]
    simp only [Nat.cast_zero, sub_zero] at h
    rw [h, zero_mul]
  · have h2 := al_succ_add_be v f k hj
    have h3 := be_nonneg v f k j
    rw [h, zero_mul] at h2
    linarith

/-- the part of the gain that stays in slice `j` -/
theorem den_ge {v f : ℕ} (hN : Nmp f) {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j ≤ v) (h : 0 < Q v f (k + 1 - j)) :
    den v f k S j ≤ (#(upC v f (k - j) (sl S j)) : ℝ) / Q v f (k + 1 - j) ∧
    (#(upC v f (k - j) (sl S j)) : ℝ) / Q v f (k + 1 - j)
      ≤ den v f (k + 1) (upC v (f + 1) k S) j := by
  constructor
  · have hs : sl S j ⊆ cube v f (k - j) := by rw [← sl_cube v f k hj]; exact sl_mono hS j
    have h1 := hN v (k - j) (sl S j) hs
    have e : k - (j : ℤ) + 1 = k + 1 - j := by ring
    rw [e] at h1
    unfold den
    rcases (Q_nonneg v f (k - j)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact div_nonneg (Nat.cast_nonneg _) h.le
    · rw [div_le_div_iff₀ h0 h]; exact h1
  · unfold den
    apply div_le_div_of_nonneg_right _ h.le
    exact_mod_cast card_le_card (up_sl_subset S hj)

theorem al_term_nonneg {v f : ℕ} (hN : Nmp f) {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j ≤ v) :
    0 ≤ al v f k j * (den v f (k + 1) (upC v (f + 1) k S) j - den v f k S j) := by
  rcases (Q_nonneg v f (k + 1 - j)).eq_or_lt with h0 | h0
  · rw [al_eq_zero hj h0.symm, zero_mul]
  · have := den_ge hN hS hj h0
    exact mul_nonneg (al_nonneg _ _ _ _) (by linarith [this.1, this.2])

theorem be_term_nonneg' {v f : ℕ} {k : ℤ} {S : Finset (Fin (f + 1) → ℕ)}
    (hS : S ⊆ cube v (f + 1) k) {j : ℕ} (hj : j < v) :
    0 ≤ be v f k j * (den v f (k + 1) (upC v (f + 1) k S) (j + 1) - den v f k S j) :=
  mul_nonneg (be_nonneg _ _ _ _) (by linarith [den_succ_ge hS (j := j) hj])

theorem nmp (f : ℕ) : Nmp f := by
  induction f with
  | zero =>
    intro v k S hS
    rw [Q_zero, Q_zero]
    by_cases h : k = 0
    · rw [ite_eq_right (by omega : ¬ (k + 1 = 0)), mul_zero]; positivity
    · have : (#S : ℝ) ≤ 0 := by
        have h1 : (#S : ℝ) ≤ #(cube v 0 k) := by exact_mod_cast card_le_card hS
        rwa [card_cube, Q_zero, ite_eq_right h] at h1
      have h2 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
      have h3 : (#S : ℝ) = 0 := le_antisymm this h2
      rw [h3, zero_mul]; positivity
  | succ f ih =>
    intro v k S hS
    have h1 := gain_identity hS
    have h2 : 0 ≤ ∑ j ∈ range (v + 1),
        al v f k j * (den v f (k + 1) (upC v (f + 1) k S) j - den v f k S j) :=
      sum_nonneg fun j hj => al_term_nonneg ih hS (by rw [mem_range] at hj; omega)
    have h3 : 0 ≤ ∑ j ∈ range v,
        be v f k j * (den v f (k + 1) (upC v (f + 1) k S) (j + 1) - den v f k S j) :=
      sum_nonneg fun j hj => be_term_nonneg' hS (by rwa [mem_range] at hj)
    linarith

end StanleyLmn
