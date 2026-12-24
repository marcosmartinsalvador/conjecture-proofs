import Mathlib

/-! Numbers for the need of one tile. -/

noncomputable section

namespace PlanarLayout

/-- **The need of a tile.** `ν² = lam² N`, `v = Γ G`, `p` the potential part, `q` the cost of the pieces. -/
theorem tile_num {σ ν v p ε q : ℝ} (s0 : 0 < σ) (ν0 : 0 ≤ ν) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 1000) (h1 : (1 - ε) * σ ^ 2 ≤ ν ^ 2) (h2 : ν ^ 2 ≤ (1 + ε) * σ ^ 2) (v0 : 0 ≤ v) (v1 : v ≤ ε * σ) (p0 : 0 ≤ p) (p1 : p ≤ ε * ν ^ 2) (q0 : 0 ≤ q) (q1 : q ≤ ε * σ) :
    σ ^ 2 / 2 ≤ (ν + v) ^ 2 + p ∧ |(ν + v) ^ 2 + p + q * √((ν + v) ^ 2 + p) - σ ^ 2| ≤ 10 * ε * σ ^ 2 ∧ (ν + v) ^ 2 + p + q * √((ν + v) ^ 2 + p) ≤ ν ^ 2 + p + 21 / 10 * σ * v + 11 / 10 * q * σ ∧ ν ^ 2 ≤ (ν + v) ^ 2 + p + q * √((ν + v) ^ 2 + p) := by
  have s2 : 0 < σ ^ 2 := by positivity
  have νσ : ν ≤ (1 + ε) * σ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ s2.le)
    nlinarith
  have ev : ε * σ ≤ 1 / 1000 * σ := mul_le_mul_of_nonneg_right e1 s0.le
  have k1 : (ν + v) ^ 2 ≤ ν ^ 2 + 21 / 10 * σ * v := by
    have a1 : (ν + v) ^ 2 = ν ^ 2 + (2 * ν + v) * v := by ring
    have a2 : (2 * ν + v) * v ≤ (21 / 10 * σ) * v := mul_le_mul_of_nonneg_right (by linarith) v0
    linarith
  have k2 : σ * v ≤ ε * σ ^ 2 := by
    calc σ * v ≤ σ * (ε * σ) := mul_le_mul_of_nonneg_left v1 s0.le
      _ = _ := by ring
  have e2 : ε * σ ^ 2 ≤ 1 / 1000 * σ ^ 2 := mul_le_mul_of_nonneg_right e1 s2.le
  have k3 : p ≤ 11 / 10 * (ε * σ ^ 2) := by
    have : ε * ν ^ 2 ≤ ε * ((1 + ε) * σ ^ 2) := mul_le_mul_of_nonneg_left h2 e0
    have : ε * (ε * σ ^ 2) ≤ 1 / 1000 * (ε * σ ^ 2) := mul_le_mul_of_nonneg_right e1 (by positivity)
    linarith
  have k4 : ν ^ 2 ≤ (ν + v) ^ 2 := by nlinarith
  have k5 : (ν + v) ^ 2 + p ≤ (11 / 10 * σ) ^ 2 := by rw [mul_pow]; linarith
  have k6 : √((ν + v) ^ 2 + p) ≤ 11 / 10 * σ := Real.sqrt_le_iff.2 ⟨by positivity, k5⟩
  have k7 : q * √((ν + v) ^ 2 + p) ≤ q * (11 / 10 * σ) := mul_le_mul_of_nonneg_left k6 q0
  have k8 : q * σ ≤ ε * σ ^ 2 := by
    calc q * σ ≤ (ε * σ) * σ := mul_le_mul_of_nonneg_right q1 s0.le
      _ = _ := by ring
  have k9 : 0 ≤ q * √((ν + v) ^ 2 + p) := by positivity
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The need of the corner tile together with the rest.** `u, w, pz`: the same numbers for the rest. -/
theorem tile0_num {σ ν v p ε q u w pz r : ℝ} (s0 : 0 < σ) (ν0 : 0 ≤ ν) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 1000) (h1 : (1 - ε) * σ ^ 2 ≤ ν ^ 2) (h2 : ν ^ 2 ≤ (1 + ε) * σ ^ 2) (v0 : 0 ≤ v) (v1 : v ≤ ε * σ) (p0 : 0 ≤ p) (p1 : p ≤ ε * ν ^ 2) (q0 : 0 ≤ q) (q1 : q ≤ ε * σ)
    (u0 : 0 ≤ u) (w0 : 0 ≤ w) (pz0 : 0 ≤ pz) (hz : (u + w) ^ 2 + pz ≤ 3 / 10 * σ ^ 2) (r0 : 0 ≤ r) (hr : r ^ 2 = ν ^ 2 + u ^ 2) :
    σ ^ 2 / 2 ≤ (r + (v + w)) ^ 2 + (p + pz) ∧ (r + (v + w)) ^ 2 + (p + pz) + q * √((r + (v + w)) ^ 2 + (p + pz)) ≤ 25 / 10 * σ ^ 2 ∧
      (r + (v + w)) ^ 2 + (p + pz) + q * √((r + (v + w)) ^ 2 + (p + pz)) ≤ ν ^ 2 + u ^ 2 + w ^ 2 + (p + pz) + 35 / 10 * σ * v + 23 / 10 * σ * w + 16 / 10 * q * σ ∧ ν ^ 2 + u ^ 2 ≤ (r + (v + w)) ^ 2 + (p + pz) + q * √((r + (v + w)) ^ 2 + (p + pz)) := by
  have s2 : 0 < σ ^ 2 := by positivity
  have νσ : ν ≤ (1 + ε) * σ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ s2.le)
    nlinarith
  have ev : ε * σ ≤ 1 / 1000 * σ := mul_le_mul_of_nonneg_right e1 s0.le
  have uw : u + w ≤ 548 / 1000 * σ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]; linarith
  have e2 : ε * σ ^ 2 ≤ 1 / 1000 * σ ^ 2 := mul_le_mul_of_nonneg_right e1 s2.le
  have k2 : σ * v ≤ ε * σ ^ 2 := by
    calc σ * v ≤ σ * (ε * σ) := mul_le_mul_of_nonneg_left v1 s0.le
      _ = _ := by ring
  have k3 : p ≤ 11 / 10 * (ε * σ ^ 2) := by
    have : ε * ν ^ 2 ≤ ε * ((1 + ε) * σ ^ 2) := mul_le_mul_of_nonneg_left h2 e0
    have : ε * (ε * σ ^ 2) ≤ 1 / 1000 * (ε * σ ^ 2) := mul_le_mul_of_nonneg_right e1 (by positivity)
    linarith
  have ru : r ≤ ν + u := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hr]; nlinarith [mul_nonneg ν0 u0]
  have rσ : r ≤ 1146 / 1000 * σ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hr, mul_pow]
    have : u ^ 2 ≤ (u + w) ^ 2 := by nlinarith
    linarith
  -- upper bound for the size
  have t1 : r + w ≤ 1001 / 1000 * σ + (u + w) := by linarith
  have t2 : (r + w) ^ 2 + pz ≤ 24 / 10 * σ ^ 2 := by
    have a1 : (r + w) ^ 2 ≤ (1001 / 1000 * σ + (u + w)) ^ 2 := by gcongr
    have a2 : (1001 / 1000 * σ + (u + w)) ^ 2 = (1001 / 1000) ^ 2 * σ ^ 2 + 2 * (1001 / 1000) * σ * (u + w) + (u + w) ^ 2 := by ring
    have a3 : 2 * (1001 / 1000) * σ * (u + w) ≤ 2 * (1001 / 1000) * σ * (548 / 1000 * σ) := by gcongr
    nlinarith
  have t3 : (r + (v + w)) ^ 2 = (r + w) ^ 2 + (2 * r + 2 * w + v) * v := by ring
  have t4 : (2 * r + 2 * w + v) * v ≤ (35 / 10 * σ) * v := mul_le_mul_of_nonneg_right (by linarith) v0
  have t5 : (r + (v + w)) ^ 2 + (p + pz) ≤ (16 / 10 * σ) ^ 2 := by rw [t3, mul_pow]; linarith
  have t6 : √((r + (v + w)) ^ 2 + (p + pz)) ≤ 16 / 10 * σ := Real.sqrt_le_iff.2 ⟨by positivity, t5⟩
  have t7 : q * √((r + (v + w)) ^ 2 + (p + pz)) ≤ q * (16 / 10 * σ) := mul_le_mul_of_nonneg_left t6 q0
  have t8 : q * σ ≤ ε * σ ^ 2 := by
    calc q * σ ≤ (ε * σ) * σ := mul_le_mul_of_nonneg_right q1 s0.le
      _ = _ := by ring
  have t9 : 0 ≤ q * √((r + (v + w)) ^ 2 + (p + pz)) := by positivity
  have t10 : r ^ 2 ≤ (r + (v + w)) ^ 2 := by nlinarith [mul_nonneg r0 v0, mul_nonneg r0 w0, sq_nonneg (v + w)]
  have t11 : (r + w) ^ 2 ≤ r ^ 2 + 23 / 10 * σ * w + w ^ 2 := by
    have : 2 * r * w ≤ 23 / 10 * σ * w := mul_le_mul_of_nonneg_right (by linarith) w0
    nlinarith
  have u2 : 0 ≤ u ^ 2 := sq_nonneg _
  refine ⟨by linarith, by rw [t3] at t7 t9 ⊢; linarith, by rw [t3] at t7 t9 ⊢; linarith, by linarith⟩

end PlanarLayout
