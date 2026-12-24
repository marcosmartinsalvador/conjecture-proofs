import conjectures.hibbard_deletion_coin.Begin

/-! Summing over all keys. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- An increasing function between `-1` and `1`. -/
noncomputable def ph (t y : ℝ) : ℝ := y / (|y| + t)

lemma ph_abs {t : ℝ} (ht : 0 < t) (y : ℝ) : |ph t y| ≤ 1 := by
  unfold ph
  have h := abs_nonneg y
  rw [abs_div, abs_of_pos (by linarith : 0 < |y| + t), div_le_one (by linarith)]
  linarith

lemma bump {t h : ℝ} (ht : 1 ≤ t) (h0 : 0 < h) (h1 : h ≤ 1) (y : ℝ) :
    1 / (y ^ 2 + t ^ 2) ≤ 4 / (t * h) * (ph t (y + h) - ph t y) := by
  have t0 : 0 < t := by linarith
  have hd : 0 < y ^ 2 + t ^ 2 := by positivity
  unfold ph
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (by linarith : 0 ≤ y + h)]
    have a1 : 0 < y + t := by linarith
    have a2 : 0 < y + h + t := by linarith
    have e : 4 / (t * h) * ((y + h) / (y + h + t) - y / (y + t)) =
        4 / ((y + t) * (y + h + t)) := by field_simp; ring
    rw [e, div_le_div_iff₀ hd (by positivity)]
    nlinarith [sq_nonneg (y - t), mul_nonneg hy t0.le]
  · rcases le_or_gt (y + h) 0 with hy' | hy'
    · rw [abs_of_neg hy, abs_of_nonpos hy']
      have a1 : 0 < -y + t := by linarith
      have a2 : 0 < -(y + h) + t := by linarith
      have e : 4 / (t * h) * ((y + h) / (-(y + h) + t) - y / (-y + t)) =
          4 / ((-y + t) * (-(y + h) + t)) := by field_simp; ring
      rw [e, div_le_div_iff₀ hd (by positivity)]
      nlinarith [sq_nonneg (y + t), mul_pos a1 h0]
    · rw [abs_of_neg hy, abs_of_pos hy']
      have a1 : 0 < -y + t := by linarith
      have a2 : 0 < y + h + t := by linarith
      have e1 : (y + h) / (h + t) ≤ (y + h) / (y + h + t) := by gcongr; linarith
      have e2 : -y / (h + t) ≤ -y / (-y + t) := by
        have : 0 ≤ -y := by linarith
        gcongr; linarith
      have e3 : h / (2 * t) ≤ h / (h + t) := by gcongr; linarith
      have e4 : (y + h) / (h + t) + -y / (h + t) = h / (h + t) := by rw [← add_div]; ring
      have e5 : h / (2 * t) ≤ (y + h) / (y + h + t) - y / (-y + t) := by
        rw [sub_eq_add_neg, ← neg_div]; linarith
      calc 1 / (y ^ 2 + t ^ 2) ≤ 1 / t ^ 2 := by gcongr; nlinarith [sq_nonneg y]
        _ ≤ 4 / (t * h) * (h / (2 * t)) := by
          have : 4 / (t * h) * (h / (2 * t)) = 2 / t ^ 2 := by field_simp; norm_num
          rw [this]; gcongr; norm_num
        _ ≤ _ := by gcongr

lemma sum_bump {t h : ℝ} (ht : 1 ≤ t) (h0 : 0 < h) (h1 : h ≤ 1) (y : ℝ) (m : ℕ) :
    ∑ x ∈ range m, 1 / ((x * h + y) ^ 2 + t ^ 2) ≤ 8 / (t * h) := by
  have t0 : 0 < t := by linarith
  calc _ ≤ ∑ x ∈ range m, 4 / (t * h) * (ph t ((x + 1 : ℕ) * h + y) - ph t (x * h + y)) := by
        refine sum_le_sum fun x _ => (bump ht h0 h1 _).trans (le_of_eq ?_)
        push_cast; congr 3; ring
    _ = 4 / (t * h) * (ph t (m * h + y) - ph t ((0 : ℕ) * h + y)) := by
        rw [← mul_sum, sum_range_sub (fun x : ℕ => ph t (x * h + y))]
    _ ≤ 4 / (t * h) * 2 := by
        gcongr
        have h2 := abs_le.1 (ph_abs t0 (m * h + y))
        have h3 := abs_le.1 (ph_abs t0 (((0 : ℕ) : ℝ) * h + y))
        linarith [h2.2, h3.1]
    _ = _ := by ring

/-- The keys are spread out, so few of them are near a given place. -/
lemma sum_keys (hnM : n ≤ M) {t : ℝ} (ht : 1 ≤ t) (z : ℤ) {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) :
    ∑ i, (∑ a ∈ A i, 1 / (((pos i a : ℝ) / M - z / M) ^ 2 + t ^ 2)) / ((A i).card : ℝ) ≤
      (16 + 2 * ∑ i, cj A i) / t := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have t0 : 0 < t := by linarith
  have hh : (n : ℝ) / M ≤ 1 := by rw [div_le_one hM]; exact_mod_cast hnM
  have h1 : ∀ i, (∑ a ∈ A i, 1 / (((pos i a : ℝ) / M - z / M) ^ 2 + t ^ 2)) / (A i).card ≤
      16 / (t * n) + 2 * cj A i / t := by
    intro i
    have hc : (0 : ℝ) < (A i).card := by exact_mod_cast (hA i).card_pos
    have h3 := cj_nonneg A i
    by_cases h4 : cj A i ≤ 1 / 2
    · have h5 : (M : ℝ) / 2 ≤ (A i).card := by
        unfold cj at h4
        have : (1 : ℝ) / 2 ≤ (A i).card / M := by linarith
        rw [le_div_iff₀ hM] at this; linarith
      have h6 : ∑ a ∈ A i, 1 / (((pos i a : ℝ) / M - z / M) ^ 2 + t ^ 2) ≤ 8 / (t * (n / M)) := by
        calc _ ≤ ∑ a : Fin M, 1 / (((pos i a : ℝ) / M - z / M) ^ 2 + t ^ 2) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
          _ = ∑ x ∈ range M, 1 / ((x * (n / M : ℝ) + ((i : ℕ) - z) / M) ^ 2 + t ^ 2) := by
              rw [← Fin.sum_univ_eq_sum_range
                (fun x : ℕ => 1 / ((x * (n / M : ℝ) + ((i : ℕ) - z) / M) ^ 2 + t ^ 2))]
              refine sum_congr rfl fun a _ => ?_
              congr 3
              unfold pos; push_cast; ring
          _ ≤ _ := sum_bump ht (by positivity) hh _ _
      calc _ ≤ 8 / (t * (n / M)) / (M / 2) := by gcongr
        _ = 16 / (t * n) := by field_simp; norm_num
        _ ≤ _ := by have : 0 ≤ 2 * cj A i / t := by positivity
                    linarith
    · push Not at h4
      have h6 : ∑ a ∈ A i, 1 / (((pos i a : ℝ) / M - z / M) ^ 2 + t ^ 2) ≤ (A i).card * (1 / t) := by
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun a _ => ?_
        gcongr
        nlinarith [sq_nonneg ((pos i a : ℝ) / M - z / M)]
      calc _ ≤ (A i).card * (1 / t) / (A i).card := by gcongr
        _ = 1 / t := by field_simp
        _ ≤ 2 * cj A i / t := by gcongr; linarith
        _ ≤ _ := by have : 0 ≤ 16 / (t * n) := by positivity
                    linarith
  refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div,
    ← mul_sum]
  field_simp

end Coin
