import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The gain of a cut: the logarithms, and the bound by a fraction. -/

namespace Coin

lemma neg_log_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : x + x ^ 2 / 2 + x ^ 3 / 3 ≤ -Real.log (1 - x) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1))
  have h2 := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  linarith

/-- The gain when an interval of length `X + Y` is cut into `X` and `Y`. -/
noncomputable def lgain (X Y : ℝ) : ℝ := X * Real.log ((X + Y) / X) + Y * Real.log ((X + Y) / Y)

lemma lgain_ge {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) : 8 / 3 * (X * Y / (X + Y)) ≤ lgain X Y := by
  have hZ : 0 < X + Y := by positivity
  set p := X / (X + Y) with hp
  set q := Y / (X + Y) with hq
  have hpq : p + q = 1 := by rw [hp, hq, ← add_div, div_self hZ.ne']
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have h1 := neg_log_ge hq0.le (by linarith : q < 1)
  have h2 := neg_log_ge hp0.le (by linarith : p < 1)
  rw [show 1 - q = p by linarith] at h1
  rw [show 1 - p = q by linarith] at h2
  have e1 : Real.log ((X + Y) / X) = -Real.log p := by
    rw [← Real.log_inv, hp, inv_div]
  have e2 : Real.log ((X + Y) / Y) = -Real.log q := by
    rw [← Real.log_inv, hq, inv_div]
  unfold lgain
  rw [e1, e2]
  have eX : X = (X + Y) * p := by rw [hp]; field_simp
  have eY : Y = (X + Y) * q := by rw [hq]; field_simp
  have e3 : X * Y / (X + Y) = (X + Y) * (p * q) := by rw [hp, hq]; field_simp
  rw [e3]
  have h3 : 8 / 3 * (p * q) ≤ p * -Real.log p + q * -Real.log q := by
    have a1 : p * (q + q ^ 2 / 2 + q ^ 3 / 3) ≤ p * -Real.log p := by gcongr
    have a2 : q * (p + p ^ 2 / 2 + p ^ 3 / 3) ≤ q * -Real.log q := by gcongr
    have hq' : q = 1 - p := by linarith
    have a3 : 8 / 3 * (p * q) ≤ p * (q + q ^ 2 / 2 + q ^ 3 / 3) + q * (p + p ^ 2 / 2 + p ^ 3 / 3) := by
      have h5 : 0 ≤ p * q * ((p - q) ^ 2) := by positivity
      have : p * (q + q ^ 2 / 2 + q ^ 3 / 3) + q * (p + p ^ 2 / 2 + p ^ 3 / 3) =
          p * q * (2 + (p + q) / 2 + ((p + q) ^ 2 + (p - q) ^ 2) / 6) := by ring
      rw [this, hpq]; nlinarith
    linarith
  calc _ = (X + Y) * (8 / 3 * (p * q)) := by ring
    _ ≤ (X + Y) * (p * -Real.log p + q * -Real.log q) := by gcongr
    _ = (X + Y) * p * -Real.log p + (X + Y) * q * -Real.log q := by ring
    _ = _ := by rw [← eX, ← eY]

end Coin
