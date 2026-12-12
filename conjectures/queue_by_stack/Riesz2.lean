import conjectures.queue_by_stack.Riesz1

/-!
# M. Riesz's argument, part 2: the `L²` identity and the `L⁴` bound for real step functions

With `s = stepR e a`, `h = hilbR e a`:
* real part of `∫ (s + ih)² = 0`: `∫ h² = ∫ s²`;
* real part of `∫ (s + ih)⁴ = 0`: `∫ h⁴ = 6 ∫ s² h² - ∫ s⁴`, and `6 s² h² ≤ h⁴/2 + 18 s⁴`,
  so `∫ h⁴ ≤ 34 ∫ s⁴`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

namespace Riesz2

private theorem re_integral {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f) :
    ∫ x : ℝ, (f x).re = (∫ x : ℝ, f x).re := by
  have := Complex.reCLM.integral_comp_comm hf
  simpa only [Complex.reCLM_apply] using this

private theorem re_sq (s h : ℝ) : (((s : ℂ) + I * (h : ℂ)) ^ 2).re = s ^ 2 - h ^ 2 := by
  simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem re_four (s h : ℝ) :
    (((s : ℂ) + I * (h : ℂ)) ^ 4).re = s ^ 4 - 6 * s ^ 2 * h ^ 2 + h ^ 4 := by
  have e4 : ((s : ℂ) + I * (h : ℂ)) ^ 4 =
      (((s : ℂ) + I * (h : ℂ)) ^ 2) * (((s : ℂ) + I * (h : ℂ)) ^ 2) := by ring
  rw [e4]
  simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem hilbR_sq (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ∫ x : ℝ, hilbR e a x ^ 2 = ∫ x : ℝ, stepR e a x ^ 2 := by
  obtain ⟨hint, hzero⟩ := Riesz1.boundary_pow_integral e a ha 2 (Or.inl rfl)
  have h1 : ∫ x : ℝ, (stepR e a x ^ 2 - hilbR e a x ^ 2) = 0 := by
    have h2 := congrArg Complex.re hzero
    rw [← re_integral hint] at h2
    simpa only [re_sq, Complex.zero_re] using h2
  rw [MeasureTheory.integral_sub (CStep1.integrable_stepR_pow e a ha 2 two_ne_zero)
    (Riesz1.integrable_hilbR_sq e a ha)] at h1
  linarith

theorem hilbR_four (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ∫ x : ℝ, hilbR e a x ^ 4 ≤ 34 * ∫ x : ℝ, stepR e a x ^ 4 := by
  obtain ⟨hint, hzero⟩ := Riesz1.boundary_pow_integral e a ha 4 (Or.inr rfl)
  have hS := CStep1.integrable_stepR_pow e a ha 4 (by norm_num)
  have hH := Riesz1.integrable_hilbR_four e a ha
  have hR : MeasureTheory.Integrable
      (fun x => stepR e a x ^ 4 - 6 * stepR e a x ^ 2 * hilbR e a x ^ 2 + hilbR e a x ^ 4) := by
    have h2 := hint.re
    simpa only [RCLike.re_to_complex, re_four] using h2
  have h0 : ∫ x : ℝ, (stepR e a x ^ 4 - 6 * stepR e a x ^ 2 * hilbR e a x ^ 2 +
      hilbR e a x ^ 4) = 0 := by
    have h2 := congrArg Complex.re hzero
    rw [← re_integral hint] at h2
    simpa only [re_four, Complex.zero_re] using h2
  have hA : MeasureTheory.Integrable (fun x =>
      (stepR e a x ^ 4 - 6 * stepR e a x ^ 2 * hilbR e a x ^ 2 + hilbR e a x ^ 4) +
        hilbR e a x ^ 4 / 2) := hR.add (hH.div_const 2)
  have hB : MeasureTheory.Integrable (fun x => 17 * stepR e a x ^ 4) := hS.const_mul 17
  have hle : ∫ x : ℝ, hilbR e a x ^ 4 ≤
      ∫ x : ℝ, ((stepR e a x ^ 4 - 6 * stepR e a x ^ 2 * hilbR e a x ^ 2 + hilbR e a x ^ 4) +
        hilbR e a x ^ 4 / 2 + 17 * stepR e a x ^ 4) := by
    apply MeasureTheory.integral_mono hH (hA.add hB)
    intro x
    simp only [Pi.add_apply]
    have := sq_nonneg (hilbR e a x ^ 2 - 6 * stepR e a x ^ 2)
    nlinarith
  rw [MeasureTheory.integral_add hA hB,
    MeasureTheory.integral_add hR (hH.div_const 2), MeasureTheory.integral_div,
    MeasureTheory.integral_const_mul, h0] at hle
  linarith

end Riesz2

end

end QueueByStack.Analysis
