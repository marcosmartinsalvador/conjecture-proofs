import conjectures.product_dimension.Explicit
import Mathlib.Analysis.SpecificLimits.Normed

/-! The claim, from `explicit_pow` by letting `r` grow. -/

open ProductDimension in
theorem result : Claim := by
  intro ε hε K
  -- `r` large: `26 (r + 2) (1 + ε) ≤ 4 ε 2 ^ r` and `K (1 + ε) ≤ 2 ^ r`
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℕ, 26 * ((r : ℝ) + 2) * (1 + ε) ≤ 4 * ε * 2 ^ r ∧
      (K : ℝ) * (1 + ε) ≤ 2 ^ r := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
    have hη : (0 : ℝ) < 4 * ε / (78 * (1 + ε)) := by positivity
    have h2 := (h1.eventually (gt_mem_nhds hη)).and
      ((Filter.eventually_ge_atTop 1).and
        ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
          (Filter.eventually_ge_atTop ((K : ℝ) * (1 + ε)))))
    obtain ⟨r, h3, h4, h5⟩ := h2.exists
    refine ⟨r, ?_, h5⟩
    have h6 : (0 : ℝ) < 2 ^ r := by positivity
    rw [pow_one, div_lt_div_iff₀ h6 (by positivity)] at h3
    have h7 : (1 : ℝ) ≤ r := by exact_mod_cast h4
    nlinarith
  obtain ⟨P, Q, iP, iQ, oP, oQ, h1, h2⟩ := explicit_pow r
  refine ⟨P, Q, iP, iQ, oP, oQ, ?_⟩
  generalize hm : min (dimension P) (dimension Q) = m at *
  generalize dimension (P × Q) = d at *
  have h1' : (d : ℝ) ≤ m + 26 * (r + 2) * 2 ^ r := by exact_mod_cast h1
  have h2' : (4 : ℝ) * (2 ^ r) ^ 2 ≤ m + 26 * (r + 2) * 2 ^ r := by exact_mod_cast h2
  have hu : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ r = u at *
  -- the error is at most `ε m`
  have h3 : 26 * ((r : ℝ) + 2) * u * (1 + ε) ≤ 4 * ε * u ^ 2 := by nlinarith
  have h4 : 26 * ((r : ℝ) + 2) * u ≤ ε * m := by nlinarith
  have h5 : (K : ℝ) ≤ m := by
    have h6 : 4 * u ^ 2 ≤ (1 + ε) * m := by linarith
    have h7 : (K : ℝ) * (1 + ε) ≤ m * (1 + ε) := by nlinarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have h6 : K ≤ m := by exact_mod_cast h5
  rw [← hm] at h6
  refine ⟨h6.trans (min_le_left _ _), h6.trans (min_le_right _ _), ?_⟩
  linarith
