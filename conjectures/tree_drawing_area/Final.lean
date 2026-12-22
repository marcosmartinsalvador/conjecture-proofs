import conjectures.tree_drawing_area.Star

/-! Section 6.3 of PROOF.md: the final size estimate. -/

namespace TreeDrawingArea

open Filter Real

structure FinH (h : ℝ) : Prop where
  c2 : 2 * h ^ (-0.0195 : ℝ) ≤ h ^ (-0.019 : ℝ)
  c3 : 56 * h ^ (-0.049 : ℝ) ≤ h ^ (-0.019 : ℝ)
  c4 : 28 * h ^ (0.95 : ℝ) ≤ h
  c5 : 3 * h ^ (1.3 : ℝ) ≤ h ^ (1.34 : ℝ)
  c6 : 12 * h ^ (0.34 : ℝ) ≤ h
  c7 : 5 * (Real.logb 2 h + 1) ≤ h ^ (0.001 : ℝ)
  c8 : 2 * h ^ (0.001 : ℝ) ≤ h

theorem ev_finH : ∀ᶠ h : ℝ in atTop, FinH h := by
  have hlog : ∀ᶠ h : ℝ in atTop, 5 * (Real.logb 2 h + 1) ≤ h ^ (0.001 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).bound
      (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [h1, ev0 10 0.001 (by norm_num), eventually_ge_atTop (1 : ℝ)] with h k1 k2 k3
    have k4 : 0 ≤ Real.log h := Real.log_nonneg k3
    have k5 : 0 < h ^ (0.001 : ℝ) := rpow_pos_of_pos (by linarith) _
    rw [Real.norm_of_nonneg k4, Real.norm_of_nonneg k5.le] at k1
    have k6 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have k7 : Real.logb 2 h ≤ 2 * Real.log h := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  filter_upwards [ev 2 (-0.0195) (-0.019) (by norm_num), ev 56 (-0.049) (-0.019) (by norm_num),
    ev 28 0.95 1 (by norm_num), ev 3 1.3 1.34 (by norm_num), ev 12 0.34 1 (by norm_num), hlog,
    ev 2 0.001 1 (by norm_num)] with h h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, by simpa using h3, h4, by simpa using h5, h6, by simpa using h7⟩

/-- the columns that are used fit into the strip -/
theorem final_bound {h d t l X : ℝ} (H : BigH h) (H' : FinH h) (ht0 : 0 ≤ t)
    (ht : t ≤ h ^ (0.001 : ℝ)) (hd : d = h - t) (hhl : h ≤ l) (hX : 1 ≤ X) (hg : gm X ≤ l * h) :
    (2 - h ^ (-0.019 : ℝ)) / d * X +
      (h ^ (0.25 : ℝ) + 2) * (5 * (t + 1) * (X / h ^ (1.3 : ℝ)) + 2) ≤ l := by
  have h1 := H.one
  have h0 : 0 < h := by linarith
  have rp : ∀ a b : ℝ, h ^ a * h ^ b = h ^ (a + b) := fun a b => (rpow_add h0 a b).symm
  have ps : ∀ a : ℝ, 0 < h ^ a := fun a => rpow_pos_of_pos h0 a
  have mo : ∀ a b : ℝ, a ≤ b → h ^ a ≤ h ^ b := fun a b hab => rpow_le_rpow_of_exponent_le h1 hab
  have e1 : h = h ^ (1 : ℝ) := (rpow_one _).symm
  have hth : 2 * t ≤ h := by have := H'.c8; linarith
  have hd0 : 0 < d := by linarith
  have hX0 : 0 < X := by linarith
  have hy1 : h ^ (-0.019 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have b1 := H.b1
  -- the number of pieces
  have k1 : (h ^ (0.25 : ℝ) + 2) * (5 * (t + 1) * (X / h ^ (1.3 : ℝ)) + 2) ≤
      20 * h ^ (-1.049 : ℝ) * X + 4 * h ^ (0.25 : ℝ) := by
    have q1 : h ^ (0.25 : ℝ) + 2 ≤ 2 * h ^ (0.25 : ℝ) := by linarith
    have q2 : t + 1 ≤ 2 * h ^ (0.001 : ℝ) := by
      have : 1 ≤ h ^ (0.001 : ℝ) := one_le_rpow h1 (by norm_num)
      linarith
    have q3 : (h ^ (0.25 : ℝ) + 2) * (t + 1) ≤ 2 * h ^ (0.25 : ℝ) * (2 * h ^ (0.001 : ℝ)) :=
      mul_le_mul q1 q2 (by linarith) (by have := ps 0.25; positivity)
    have q4 : X / h ^ (1.3 : ℝ) = X * h ^ (-1.3 : ℝ) := by
      rw [rpow_neg h0.le]; rfl
    have q5 : 0 ≤ X * h ^ (-1.3 : ℝ) := mul_nonneg hX0.le (ps _).le
    have q6 := mul_le_mul_of_nonneg_right q3 q5
    have q7 : h ^ (0.25 : ℝ) * h ^ (0.001 : ℝ) * h ^ (-1.3 : ℝ) = h ^ (-1.049 : ℝ) := by
      rw [rp, rp]; norm_num
    have q8 : 2 * h ^ (0.25 : ℝ) * (2 * h ^ (0.001 : ℝ)) * (X * h ^ (-1.3 : ℝ)) =
        4 * h ^ (-1.049 : ℝ) * X := by rw [← q7]; ring
    rw [q4]
    rw [q8] at q6
    linarith
  -- the width per mass
  have k2 : (2 - h ^ (-0.019 : ℝ)) / d ≤ (2 - h ^ (-0.019 : ℝ) + 4 * h ^ (-0.999 : ℝ)) * h ^ (-1 : ℝ) := by
    rw [div_le_iff₀ hd0, hd]
    have q1 : t ≤ h * h ^ (-0.999 : ℝ) := by
      have : h * h ^ (-0.999 : ℝ) = h ^ (0.001 : ℝ) := by nth_rw 1 [e1]; rw [rp]; norm_num
      rw [this]; exact ht
    have q2 : h ^ (-1 : ℝ) * h = 1 := by rw [rpow_neg_one]; exact inv_mul_cancel₀ h0.ne'
    have q3 : 0 < h ^ (-1 : ℝ) := ps _
    have q4 : 0 < h ^ (-0.999 : ℝ) := ps _
    have q0 : 0 < h ^ (-0.019 : ℝ) := ps _
    generalize h ^ (-0.019 : ℝ) = y at *
    generalize h ^ (-0.999 : ℝ) = f at *
    generalize h ^ (-1 : ℝ) = i at *
    have q5 : i * t ≤ f := by
      have := mul_le_mul_of_nonneg_left q1 q3.le
      have e : i * (h * f) = f := by rw [← mul_assoc, q2, one_mul]
      linarith
    have q6 : i * t ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hth q3.le
      linarith
    have q7 : 0 ≤ i * t := by positivity
    have e : (2 - y + 4 * f) * i * (h - t) = (2 - y + 4 * f) * (i * h - i * t) := by ring
    rw [e, q2]
    nlinarith
  have k3 := mul_le_mul_of_nonneg_right k2 hX0.le
  rcases le_total X (h ^ (1.95 : ℝ)) with hc | hc
  · -- few vertices
    have q1 : h ^ (-1 : ℝ) * X ≤ h ^ (0.95 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hc (ps (-1)).le
      rw [rp] at this; norm_num at this ⊢; exact this
    have q2 : h ^ (-1.049 : ℝ) * X ≤ h ^ (0.95 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hc (ps (-1.049)).le
      rw [rp] at this
      exact this.trans (mo _ _ (by norm_num))
    have q3 : h ^ (0.25 : ℝ) ≤ h ^ (0.95 : ℝ) := mo _ _ (by norm_num)
    have q4 : 4 * h ^ (-0.999 : ℝ) ≤ h ^ (-0.019 : ℝ) + 2 := by
      have a1 := mo (-0.999) (-0.049) (by norm_num)
      have a2 := H'.c3
      have a3 := ps (-0.049)
      linarith
    have q5 : (2 - h ^ (-0.019 : ℝ) + 4 * h ^ (-0.999 : ℝ)) * h ^ (-1 : ℝ) * X ≤
        4 * h ^ (0.95 : ℝ) := by
      have := mul_le_mul_of_nonneg_right
        (by linarith : 2 - h ^ (-0.019 : ℝ) + 4 * h ^ (-0.999 : ℝ) ≤ 4)
        (mul_nonneg (ps (-1)).le hX0.le)
      linarith
    have := H'.c4
    linarith
  · -- many vertices
    have q1 : X ^ (-0.01 : ℝ) ≤ h ^ (-0.0195 : ℝ) := by
      have := rpow_le_rpow_of_nonpos (ps 1.95) hc (by norm_num : (-0.01 : ℝ) ≤ 0)
      rw [← rpow_mul h0.le] at this
      norm_num at this ⊢
      exact this
    have q2 : X * (2 - h ^ (-0.0195 : ℝ)) * h ^ (-1 : ℝ) ≤ l := by
      have q3 : X * (2 - h ^ (-0.0195 : ℝ)) ≤ l * h := by
        refine le_trans ?_ hg
        unfold gm
        rw [rpow99 hX0]
        have := mul_le_mul_of_nonneg_left q1 hX0.le
        linarith
      have := mul_le_mul_of_nonneg_right q3 (ps (-1)).le
      have e : l * h * h ^ (-1 : ℝ) = l := by
        rw [rpow_neg_one, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
      linarith
    refine le_trans ?_ q2
    have q4 : h ^ (0.25 : ℝ) ≤ h ^ (-0.049 : ℝ) * (h ^ (-1 : ℝ) * X) := by
      have a1 := mul_le_mul_of_nonneg_left hc (ps (-1.049)).le
      rw [rp] at a1
      have a2 : h ^ (-0.049 : ℝ) * (h ^ (-1 : ℝ) * X) = h ^ (-1.049 : ℝ) * X := by
        rw [← mul_assoc, rp]; norm_num
      rw [a2]
      exact (mo _ _ (by norm_num)).trans a1
    have q5 : h ^ (-1.049 : ℝ) * X = h ^ (-0.049 : ℝ) * (h ^ (-1 : ℝ) * X) := by
      rw [← mul_assoc, rp]; norm_num
    have q6 := mo (-0.999) (-0.049) (by norm_num)
    have q7 : 0 < h ^ (-1 : ℝ) * X := mul_pos (ps _) hX0
    have c2 := H'.c2
    have c3 := H'.c3
    have q8 := mul_le_mul_of_nonneg_right
      (by linarith : 2 - h ^ (-0.019 : ℝ) + 4 * h ^ (-0.999 : ℝ) + 24 * h ^ (-0.049 : ℝ) ≤
        2 - h ^ (-0.0195 : ℝ)) q7.le
    have e2 : X * (2 - h ^ (-0.0195 : ℝ)) * h ^ (-1 : ℝ) =
        (2 - h ^ (-0.0195 : ℝ)) * (h ^ (-1 : ℝ) * X) := by ring
    have e3 : (2 - h ^ (-0.019 : ℝ) + 4 * h ^ (-0.999 : ℝ)) * h ^ (-1 : ℝ) * X =
        (2 - h ^ (-0.019 : ℝ) + 4 * h ^ (-0.999 : ℝ)) * (h ^ (-1 : ℝ) * X) := by ring
    rw [e2]
    rw [e3] at k3
    linarith

end TreeDrawingArea
