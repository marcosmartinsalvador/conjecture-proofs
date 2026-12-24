import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The loss of the entropy inequality for two answers. -/

namespace UCL
open Real

/-- the loss -/
noncomputable def r (u v : ℝ) : ℝ :=
  (1 - u) * negMulLog v + (1 - v) * negMulLog u - negMulLog (u + v - u * v)

lemma r_symm (u v : ℝ) : r u v = r v u := by
  unfold r; rw [show v + u - v * u = u + v - u * v by ring]; ring

/-- the exact identity -/
lemma binEntropy_mul (u v : ℝ) :
    binEntropy ((1 - u) * (1 - v)) =
      (1 - u) * binEntropy v + (1 - v) * binEntropy u - r u v := by
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, r]
  rw [negMulLog_mul, show 1 - (1 - u) * (1 - v) = u + v - u * v by ring]
  ring

lemma r_le_a {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) :
    r u v ≤ (1 - v) * negMulLog u := by
  have h := concaveOn_negMulLog.2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hv0)
    hu0 (show 0 ≤ 1 - u by linarith) (by ring)
  simp only [smul_eq_mul, negMulLog_one, mul_zero, zero_add, mul_one] at h
  unfold r
  rw [show u + v - u * v = u + (1 - u) * v by ring]
  linarith

/-- `-p ln p ≤ 2 √p √(1-p)` -/
lemma nml_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : negMulLog p ≤ 2 * (√p * √(1 - p)) := by
  rcases h0.eq_or_lt with rfl | hp
  · simp
  have hs : 0 < √p := sqrt_pos.2 hp
  have hs2 : √p * √p = p := mul_self_sqrt h0
  have hs1 : √p ≤ 1 := sqrt_le_one.2 h1
  have hl : log p = 2 * log (√p) := by rw [log_sqrt h0]; ring
  have a := one_sub_inv_le_log_of_pos hs
  have b : √p * (1 - (√p)⁻¹) = √p - 1 := by field_simp
  have c : negMulLog p ≤ 2 * (√p * (1 - √p)) := by
    unfold negMulLog
    rw [hl]
    have : √p * √p * (1 - (√p)⁻¹) ≤ √p * √p * log (√p) := by gcongr
    rw [hs2] at this
    have e : p * (1 - (√p)⁻¹) = √p * (√p - 1) := by rw [← hs2, mul_assoc]; rw [show √(√p * √p) = √p by rw [hs2], b]
    nlinarith
  have d : 1 - √p ≤ √(1 - p) := by
    apply le_sqrt_of_sq_le
    nlinarith
  refine c.trans ?_
  gcongr

lemma h_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : binEntropy p ≤ 4 * (√p * √(1 - p)) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have a := nml_le h0 h1
  have b := nml_le (p := 1 - p) (by linarith) (by linarith)
  rw [show 1 - (1 - p) = p by ring] at b
  nlinarith

/-- two parts of a sum -/
lemma split_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog a + negMulLog b - negMulLog (a + b) ≤ 4 * (√a * √b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hb.eq_or_lt with rfl | hb
  · simp
  have hs : 0 < a + b := by positivity
  have h := h_le (p := a / (a + b)) (by positivity) ((div_le_one hs).2 (by linarith))
  have e1 : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  have e : (a + b) * binEntropy (a / (a + b)) = negMulLog a + negMulLog b - negMulLog (a + b) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, e1]
    unfold negMulLog
    rw [log_div ha.ne' hs.ne', log_div hb.ne' hs.ne']
    field_simp; ring
  rw [e1, sqrt_div ha.le, sqrt_div hb.le] at h
  have hq : √(a + b) * √(a + b) = a + b := mul_self_sqrt hs.le
  have hq0 : 0 < √(a + b) := sqrt_pos.2 hs
  rw [← e]
  calc (a + b) * binEntropy (a / (a + b))
      ≤ (a + b) * (4 * (√a / √(a + b) * (√b / √(a + b)))) := by gcongr
    _ = 4 * (√a * √b) * ((a + b) / (√(a + b) * √(a + b))) := by field_simp
    _ = _ := by rw [hq, div_self hs.ne', mul_one]

lemma r_le_c {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) :
    r u v ≤ 4 * (√u * √v) := by
  have h1 := split_le hu0 (mul_nonneg (show 0 ≤ 1 - u by linarith) hv0)
  rw [negMulLog_mul] at h1
  have h2 := negMulLog_nonneg (x := 1 - u) (by linarith) (by linarith)
  have h3 := negMulLog_nonneg hu0 hu1
  have h4 : √((1 - u) * v) ≤ √v := sqrt_le_sqrt (by nlinarith)
  have h5 : √u * √((1 - u) * v) ≤ √u * √v := by gcongr
  unfold r
  rw [show u + v - u * v = u + (1 - u) * v by ring]
  nlinarith

/-- the answer `true` when it is the rarer one, else 0 -/
noncomputable def ww (u : ℝ) : ℝ := if u ≤ 1 / 2 then u else 0

lemma ww_nonneg {u : ℝ} (h : 0 ≤ u) : 0 ≤ ww u := by unfold ww; split_ifs <;> simp [h]

/-- `1 - u ≤ 2 h(u)` for `u ≥ 1/2` -/
lemma one_sub_le_h {u : ℝ} (h0 : 1 / 2 ≤ u) (h1 : u ≤ 1) : 1 - u ≤ 2 * binEntropy u := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have hp : 0 < 1 - u := by linarith
  have a := negMulLog_nonneg (x := u) (by linarith) h1.le
  have b : log (1 - u) ≤ - log 2 := by
    rw [← log_inv]; exact log_le_log hp (by norm_num; linarith)
  have c := log_two_gt_d9
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have : (1 - u) * (1 / 2) ≤ negMulLog (1 - u) := by unfold negMulLog; nlinarith
  linarith

/-- the bound used: either both answers are the rare one, or the loss is at most twice the product of the entropies -/
lemma r_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    r u v ≤ 4 * (√(ww u) * √(ww v)) + 2 * (binEntropy u * binEntropy v) := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 1 / 2 ≤ b → b ≤ 1 →
      r a b ≤ 2 * (binEntropy a * binEntropy b) := by
    intro a b ha0 ha1 hb hb1
    have h1 := r_le_a ha0 ha1 (show 0 ≤ b by linarith)
    have h2 : negMulLog a ≤ binEntropy a := by
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have := negMulLog_nonneg (x := 1 - a) (by linarith) (by linarith)
      linarith
    have h3 := one_sub_le_h hb hb1
    have h4 := negMulLog_nonneg ha0 ha1
    calc r a b ≤ (1 - b) * negMulLog a := h1
      _ ≤ (2 * binEntropy b) * binEntropy a := mul_le_mul h3 h2 h4 (by linarith)
      _ = _ := by ring
  have hs : 0 ≤ 4 * (√(ww u) * √(ww v)) := by positivity
  rcases le_total (1 / 2) v with hv | hv
  · linarith [key hu0 hu1 hv hv1]
  rcases le_total (1 / 2) u with hu | hu
  · rw [r_symm, mul_comm (binEntropy u)]; linarith [key hv0 hv1 hu hu1]
  · have h1 := r_le_c hu0 hu1 hv0
    have h2 := mul_nonneg (binEntropy_nonneg hu0 hu1) (binEntropy_nonneg hv0 hv1)
    unfold ww; rw [ite_eq_left hu, ite_eq_left hv]; linarith

end UCL
