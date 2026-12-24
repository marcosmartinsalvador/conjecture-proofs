import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The loss of the entropy inequality for two answers. -/

namespace UCV
open Real

/-- `h u = binEntropy u`; the loss `r u v`. -/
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

lemma nml_le_h {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : negMulLog u ≤ binEntropy u := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have := negMulLog_nonneg (x := 1 - u) (by linarith) (by linarith)
  linarith

/-- first bound: concavity -/
lemma r_le_a {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (_hv1 : v ≤ 1) :
    r u v ≤ (1 - v) * negMulLog u := by
  have h := concaveOn_negMulLog.2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hv0)
    hu0 (show 0 ≤ 1 - u by linarith) (by ring)
  simp only [smul_eq_mul, negMulLog_one, mul_zero, zero_add, mul_one] at h
  unfold r
  rw [show u + v - u * v = u + (1 - u) * v by ring]
  linarith

lemma r_le_b {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    r u v ≤ (1 - u) * negMulLog v := by
  rw [r_symm]; exact r_le_a hv0 hv1 hu0 hu1

lemma r_le_hu {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    r u v ≤ binEntropy u := by
  have h1 := r_le_a hu0 hu1 hv0 hv1
  have h2 := negMulLog_nonneg hu0 hu1
  have h3 := nml_le_h hu0 hu1
  nlinarith

lemma r_le_hv {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    r u v ≤ binEntropy v := by
  rw [r_symm]; exact r_le_hu hv0 hv1 hu0 hu1

/-- two parts of a sum lose at most `(a + b) ln 2` -/
lemma split_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog a + negMulLog b - negMulLog (a + b) ≤ (a + b) * log 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp; positivity
  rcases hb.eq_or_lt with rfl | hb
  · simp; positivity
  have hs : 0 < a + b := by positivity
  have h := binEntropy_le_log_two (p := a / (a + b))
  have e : (a + b) * binEntropy (a / (a + b)) = negMulLog a + negMulLog b - negMulLog (a + b) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - a / (a + b) = b / (a + b) by
      field_simp; ring]
    unfold negMulLog
    rw [log_div ha.ne' hs.ne', log_div hb.ne' hs.ne']
    field_simp; ring
  rw [← e]; exact mul_le_mul_of_nonneg_left h hs.le

lemma r_le_c {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (_hv1 : v ≤ 1) :
    r u v ≤ (u + v) * log 2 := by
  have h1 := split_le hu0 (mul_nonneg (show 0 ≤ 1 - u by linarith) hv0)
  rw [negMulLog_mul] at h1
  have h2 := negMulLog_nonneg (x := 1 - u) (by linarith) (by linarith)
  have h3 := negMulLog_nonneg hu0 hu1
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold r
  rw [show u + v - u * v = u + (1 - u) * v by ring]
  have h4 : (u + (1 - u) * v) * log 2 ≤ (u + v) * log 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hl; nlinarith
  nlinarith

/-- `h u ≥ 2 u (1 - u)` -/
lemma two_mul_le_h {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 2 * (u * (1 - u)) ≤ binEntropy u := by
  rcases hu0.eq_or_lt with rfl | h0
  · simp
  rcases hu1.eq_or_lt with rfl | h1
  · simp
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  have a := log_le_sub_one_of_pos h0
  have b := log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
  nlinarith [mul_le_mul_of_nonneg_left a h0.le,
    mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - u by linarith)]

/-- a number with small entropy is close to 0 or to 1 -/
lemma small_or_large {u K : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hK : binEntropy u ≤ K) :
    u ≤ K ∨ 1 - u ≤ K := by
  have h := two_mul_le_h hu0 hu1
  rcases le_total u (1 / 2) with h1 | h1
  · left; nlinarith
  · right; nlinarith

lemma le_h_div {u K : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hK0 : 0 < K) (hK1 : K < 1) (hu : u ≤ K) :
    u ≤ binEntropy u / log K⁻¹ := by
  have hl : 0 < log K⁻¹ := log_pos ((one_lt_inv₀ hK0).2 hK1)
  rw [le_div_iff₀ hl]
  rcases hu0.eq_or_lt with rfl | h0
  · simp
  refine le_trans ?_ (nml_le_h hu0 hu1)
  have : log u ≤ log K := log_le_log h0 hu
  unfold negMulLog; rw [log_inv]
  nlinarith

/-- the two-variable bound -/
lemma r_le {u v K : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hK0 : 0 < K) (hK1 : K < 1) :
    r u v ≤ binEntropy u * binEntropy v / K +
      (K + log 2 / log K⁻¹) * (binEntropy u + binEntropy v) := by
  have hl : 0 < log K⁻¹ := log_pos ((one_lt_inv₀ hK0).2 hK1)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hu := binEntropy_nonneg hu0 hu1
  have hv := binEntropy_nonneg hv0 hv1
  have hq : 0 ≤ log 2 / log K⁻¹ := by positivity
  have hrest : 0 ≤ (K + log 2 / log K⁻¹) * (binEntropy u + binEntropy v) := by positivity
  have hprod : 0 ≤ binEntropy u * binEntropy v / K := by positivity
  rcases le_total K (binEntropy u) with h | h
  · have : binEntropy v ≤ binEntropy u * binEntropy v / K := by
      rw [le_div_iff₀ hK0]; nlinarith
    linarith [r_le_hv hu0 hu1 hv0 hv1]
  rcases le_total K (binEntropy v) with h' | h'
  · have : binEntropy u ≤ binEntropy u * binEntropy v / K := by
      rw [le_div_iff₀ hK0]; nlinarith
    linarith [r_le_hu hu0 hu1 hv0 hv1]
  refine le_trans ?_ (le_add_of_nonneg_left hprod)
  rcases small_or_large hv0 hv1 h' with hv2 | hv2
  · rcases small_or_large hu0 hu1 h with hu2 | hu2
    · have a := le_h_div hu0 hu1 hK0 hK1 hu2
      have b := le_h_div hv0 hv1 hK0 hK1 hv2
      calc r u v ≤ (u + v) * log 2 := r_le_c hu0 hu1 hv0 hv1
        _ ≤ (binEntropy u / log K⁻¹ + binEntropy v / log K⁻¹) * log 2 := by gcongr
        _ = log 2 / log K⁻¹ * (binEntropy u + binEntropy v) := by ring
        _ ≤ _ := by gcongr; linarith
    · have a := r_le_b hu0 hu1 hv0 hv1
      have b := nml_le_h hv0 hv1
      have c := negMulLog_nonneg hv0 hv1
      calc r u v ≤ (1 - u) * negMulLog v := a
        _ ≤ K * binEntropy v := by gcongr
        _ ≤ (K + log 2 / log K⁻¹) * (binEntropy u + binEntropy v) := by
            gcongr <;> linarith
  · have a := r_le_a hu0 hu1 hv0 hv1
    have b := nml_le_h hu0 hu1
    have c := negMulLog_nonneg hu0 hu1
    calc r u v ≤ (1 - v) * negMulLog u := a
      _ ≤ K * binEntropy u := by gcongr
      _ ≤ (K + log 2 / log K⁻¹) * (binEntropy u + binEntropy v) := by
          gcongr <;> linarith

end UCV
