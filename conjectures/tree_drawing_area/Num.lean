import Mathlib

/-! Size estimates with real powers. -/

namespace TreeDrawingArea

open Filter Real

/-- a smaller power loses against a bigger one -/
theorem ev (c a b : ℝ) (h : a < b) : ∀ᶠ D : ℝ in atTop, c * D ^ a ≤ D ^ b := by
  have h1 : Tendsto (fun D : ℝ => D ^ (b - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [h1.eventually_ge_atTop c, eventually_gt_atTop 0] with D h2 h3
  have : D ^ b = D ^ (b - a) * D ^ a := by rw [← rpow_add h3]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right h2 (rpow_nonneg h3.le _)

theorem ev0 (c b : ℝ) (h : 0 < b) : ∀ᶠ D : ℝ in atTop, c ≤ D ^ b :=
  (tendsto_rpow_atTop h).eventually_ge_atTop c

/-- the need of a tree of mass `x` -/
noncomputable def gm (x : ℝ) : ℝ := 2 * x - x ^ (0.99 : ℝ)

/-- the area kept for a tree of mass `x` at the scale `D` -/
noncomputable def GD (D x : ℝ) : ℝ := 2 * x - x ^ (0.99 : ℝ) / 2 - x * D ^ (-0.03 : ℝ)

theorem rpow99 {x : ℝ} (hx : 0 < x) : x ^ (0.99 : ℝ) = x * x ^ (-0.01 : ℝ) := by
  nth_rw 2 [← rpow_one x]; rw [← rpow_add hx]; norm_num

theorem rpow99_le {x : ℝ} (hx : 1 ≤ x) : x ^ (0.99 : ℝ) ≤ x := by
  nth_rw 2 [← rpow_one x]; exact rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem gm_ge {x : ℝ} (hx : 1 ≤ x) : x ≤ gm x := by
  have := rpow99_le hx; unfold gm; linarith

theorem gm_le {x : ℝ} (hx : 0 ≤ x) : gm x ≤ 2 * x := by
  have := rpow_nonneg hx (0.99 : ℝ); unfold gm; linarith

theorem GD_le {D x : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) : GD D x ≤ 2 * x := by
  have h1 := rpow_nonneg hx (0.99 : ℝ)
  have h2 := mul_nonneg hx (rpow_nonneg hD (-0.03 : ℝ)); unfold GD; linarith

theorem GD_nonneg {D x : ℝ} (hD : 1 ≤ D) (hx : 1 ≤ x) : 0 ≤ GD D x := by
  have h1 := rpow99_le hx
  have h2 : D ^ (-0.03 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hD (by norm_num)
  have h3 : x * D ^ (-0.03 : ℝ) ≤ x * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
  unfold GD; linarith

/-- everything that is used about the size of `D` in the scale induction -/
structure Big (D : ℝ) : Prop where
  one : 1 ≤ D
  a1 : 8 * D ^ (1.1 : ℝ) ≤ D ^ (1.4245 : ℝ)
  a2 : 32 * D ^ (-0.102 : ℝ) ≤ D ^ (-0.05 : ℝ)
  a3 : 16 * D ^ (-0.976 : ℝ) ≤ D ^ (-0.05 : ℝ)
  a4 : 32 ≤ D ^ (0.3745 : ℝ)
  a5 : 8 * D ^ (0.874 : ℝ) ≤ D ^ (0.976 : ℝ)
  a6 : 4 * D ^ (1.924 : ℝ) ≤ D ^ (2.1 : ℝ)
  a7 : 10 * D ^ (-0.15 : ℝ) ≤ D ^ (-0.048 : ℝ)
  a8 : 16 * D ^ (-0.05 : ℝ) ≤ D ^ (-0.0185 : ℝ)
  a9 : 8 * D ^ (-0.03 : ℝ) ≤ D ^ (-0.0185 : ℝ)
  a10 : 32 * D ^ (-0.048 : ℝ) ≤ D ^ (-0.0185 : ℝ)
  a11 : 16 * D ^ (-0.0385 : ℝ) ≤ D ^ (-0.0231 : ℝ)
  a12 : 2 * D ^ (-0.03 : ℝ) ≤ D ^ (-0.0231 : ℝ)
  a13 : 8 ≤ D ^ (0.0385 : ℝ)
  a14 : 3 * D ^ (1.617 : ℝ) ≤ D ^ (2.1 : ℝ)
  a15 : 2 * D ^ (0.77 : ℝ) ≤ D
  a16 : 2 ≤ D ^ (0.05 : ℝ)

theorem ev_big : ∀ᶠ D : ℝ in atTop, Big D := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), ev 8 1.1 1.4245 (by norm_num),
    ev 32 (-0.102) (-0.05) (by norm_num), ev 16 (-0.976) (-0.05) (by norm_num),
    ev0 32 0.3745 (by norm_num), ev 8 0.874 0.976 (by norm_num), ev 4 1.924 2.1 (by norm_num),
    ev 10 (-0.15) (-0.048) (by norm_num), ev 16 (-0.05) (-0.0185) (by norm_num),
    ev 8 (-0.03) (-0.0185) (by norm_num), ev 32 (-0.048) (-0.0185) (by norm_num),
    ev 16 (-0.0385) (-0.0231) (by norm_num), ev 2 (-0.03) (-0.0231) (by norm_num),
    ev0 8 0.0385 (by norm_num), ev 3 1.617 2.1 (by norm_num), ev 2 0.77 1 (by norm_num),
    ev0 2 0.05 (by norm_num)]
    with D h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, by simpa using h15, h16⟩

variable {D : ℝ}

/-- a big child pays for more than its share of the triangle -/
theorem Big.pays (h : Big D) {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ D ^ (1.85 : ℝ)) :
    (1 + D ^ (-0.05 : ℝ)) * gm x ≤ (1 - 2 * D ^ (-0.048 : ℝ)) * GD D x := by
  have hD : 0 < D := by linarith [h.one]
  have hx0 : 0 < x := by linarith
  have hz : D ^ (-0.0185 : ℝ) ≤ x ^ (-0.01 : ℝ) := by
    have := rpow_le_rpow_of_nonpos hx0 hx' (by norm_num : (-0.01 : ℝ) ≤ 0)
    rw [← rpow_mul hD.le] at this
    norm_num at this ⊢
    exact this
  have hz1 : x ^ (-0.01 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have h1 := h.a8
  have h2 := h.a9
  have h3 := h.a10
  have p1 : 0 < D ^ (-0.05 : ℝ) := rpow_pos_of_pos hD _
  have p2 : 0 < D ^ (-0.03 : ℝ) := rpow_pos_of_pos hD _
  have p3 : 0 < D ^ (-0.048 : ℝ) := rpow_pos_of_pos hD _
  have p4 : 0 < x ^ (-0.01 : ℝ) := rpow_pos_of_pos hx0 _
  unfold gm GD
  rw [rpow99 hx0]
  generalize x ^ (-0.01 : ℝ) = z at *
  generalize D ^ (-0.05 : ℝ) = e at *
  generalize D ^ (-0.03 : ℝ) = f at *
  generalize D ^ (-0.048 : ℝ) = k at *
  have e1 : (1 + e) * (2 * x - x * z) = x * ((1 + e) * (2 - z)) := by ring
  have e2 : (1 - 2 * k) * (2 * x - x * z / 2 - x * f) = x * ((1 - 2 * k) * (2 - z / 2 - f)) := by ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  have q1 : 0 < e * z := mul_pos p1 p4
  have q2 : 0 < k * z := mul_pos p3 p4
  have q3 : 0 < k * f := mul_pos p3 p2
  nlinarith

/-- the small children keep enough for the next scale -/
theorem Big.next (h : Big D) {x : ℝ} (hx : 0 ≤ x) :
    GD (D ^ (0.77 : ℝ)) x ≤ (1 - 4 / D ^ (0.0385 : ℝ)) * GD D x := by
  have hD : 0 < D := by linarith [h.one]
  have h1 := h.a11
  have h2 := h.a12
  have e : (D ^ (0.77 : ℝ)) ^ (-0.03 : ℝ) = D ^ (-0.0231 : ℝ) := by
    rw [← rpow_mul hD.le]; norm_num
  have e' : 4 / D ^ (0.0385 : ℝ) = 4 * D ^ (-0.0385 : ℝ) := by
    rw [rpow_neg hD.le]; ring
  have h3 := GD_le hD.le hx
  have p1 : 0 < D ^ (-0.0385 : ℝ) := rpow_pos_of_pos hD _
  have h4 : D ^ (-0.0385 : ℝ) * GD D x ≤ D ^ (-0.0385 : ℝ) * (2 * x) :=
    mul_le_mul_of_nonneg_left h3 p1.le
  rw [e']
  have h5 : GD (D ^ (0.77 : ℝ)) x = GD D x - x * (D ^ (-0.0231 : ℝ) - D ^ (-0.03 : ℝ)) := by
    unfold GD; rw [e]; ring
  rw [h5]
  have h6 : x * (8 * D ^ (-0.0385 : ℝ)) ≤ x * (D ^ (-0.0231 : ℝ) - D ^ (-0.03 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hx
  nlinarith

end TreeDrawingArea
