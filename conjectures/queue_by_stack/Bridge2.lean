import conjectures.queue_by_stack.Bridge1
import conjectures.queue_by_stack.Riesz2

/-!
# The first two classical theorems, proved: `HilbertL2` and `HilbertL4`

For `u : Fin N → ℂ` put `h₁ = hilbR e (jumps of Re u)`, `h₂ = hilbR e (jumps of Im u)`. Then
`‖stepHilbert e u x‖² = h₁² + h₂²` (`Bridge1.stepHilbert_eq`), and
* `∫ h₁² + ∫ h₂² = ∑ cellWidth · ((Re u)² + (Im u)²) = stepPow 2 e u`
  (`Riesz2.hilbR_sq`, `Bridge1.integral_stepR_pow`);
* `‖stepHilbert‖⁴ ≤ 2 h₁⁴ + 2 h₂⁴` and `(Re u)⁴ + (Im u)⁴ ≤ ‖u‖⁴`, so
  `∫ ‖stepHilbert‖⁴ ≤ 68 · stepPow 4 e u` (`Riesz2.hilbR_four`).
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

namespace Bridge2

private theorem norm_sq_ofReal_add (r s : ℝ) :
    ‖(r : ℂ) + I * (s : ℂ)‖ ^ 2 = r ^ 2 + s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private theorem norm_sq_stepHilbert {N : ℕ} (e : Fin (N + 1) → ℝ) (u : Fin N → ℂ) (x : ℝ) :
    ‖stepHilbert e u x‖ ^ 2 =
      hilbR e (jumpR fun j => (u j).re) x ^ 2 + hilbR e (jumpR fun j => (u j).im) x ^ 2 := by
  rw [Bridge1.stepHilbert_eq, norm_sq_ofReal_add]

private theorem norm_sq_parts (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

end Bridge2

/-- **The Hilbert transform preserves the `L²` norm** (for step functions). -/
theorem hilbertL2 : HilbertL2 := by
  intro N e u he
  have hpt := Bridge2.norm_sq_stepHilbert e u
  simp_rw [hpt]
  have i1 := Riesz1.integrable_hilbR_sq e (jumpR fun j => (u j).re) (Bridge1.sum_jumpR _)
  have i2 := Riesz1.integrable_hilbR_sq e (jumpR fun j => (u j).im) (Bridge1.sum_jumpR _)
  refine ⟨i1.add i2, ?_⟩
  rw [MeasureTheory.integral_add i1 i2, Riesz2.hilbR_sq e _ (Bridge1.sum_jumpR _),
    Riesz2.hilbR_sq e _ (Bridge1.sum_jumpR _), Bridge1.integral_stepR_pow e he _ 2 two_ne_zero,
    Bridge1.integral_stepR_pow e he _ 2 two_ne_zero, ← Finset.sum_add_distrib]
  unfold stepPow
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Bridge2.norm_sq_parts]
  ring

/-- **The Hilbert transform is bounded on `L⁴`** (M. Riesz; for step functions). -/
theorem hilbertL4 : HilbertL4 := by
  refine ⟨68, fun N e u he => ?_⟩
  set a₁ := jumpR fun j => (u j).re with ha₁
  set a₂ := jumpR fun j => (u j).im with ha₂
  have s₁ : ∑ k, a₁ k = 0 := Bridge1.sum_jumpR _
  have s₂ : ∑ k, a₂ k = 0 := Bridge1.sum_jumpR _
  have hpt : ∀ x, ‖stepHilbert e u x‖ ^ 4 = (hilbR e a₁ x ^ 2 + hilbR e a₂ x ^ 2) ^ 2 := by
    intro x
    rw [← Bridge2.norm_sq_stepHilbert]
    ring
  simp_rw [hpt]
  have i1 := (Riesz1.integrable_hilbR_four e a₁ s₁).const_mul 2
  have i2 := (Riesz1.integrable_hilbR_four e a₂ s₂).const_mul 2
  have hle : ∀ x, (hilbR e a₁ x ^ 2 + hilbR e a₂ x ^ 2) ^ 2 ≤
      2 * hilbR e a₁ x ^ 4 + 2 * hilbR e a₂ x ^ 4 := by
    intro x
    nlinarith [sq_nonneg (hilbR e a₁ x ^ 2 - hilbR e a₂ x ^ 2)]
  have hmeas : Measurable fun x => (hilbR e a₁ x ^ 2 + hilbR e a₂ x ^ 2) ^ 2 :=
    (((CStep1.measurable_hilbR e a₁).pow_const 2).add
      ((CStep1.measurable_hilbR e a₂).pow_const 2)).pow_const 2
  have hint : MeasureTheory.Integrable fun x => (hilbR e a₁ x ^ 2 + hilbR e a₂ x ^ 2) ^ 2 := by
    refine (i1.add i2).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle x
  refine ⟨hint, ?_⟩
  have h1 : ∫ x, (hilbR e a₁ x ^ 2 + hilbR e a₂ x ^ 2) ^ 2 ≤
      ∫ x, (2 * hilbR e a₁ x ^ 4 + 2 * hilbR e a₂ x ^ 4) :=
    MeasureTheory.integral_mono hint (i1.add i2) hle
  rw [MeasureTheory.integral_add i1 i2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at h1
  have r1 := Riesz2.hilbR_four e a₁ s₁
  have r2 := Riesz2.hilbR_four e a₂ s₂
  rw [Bridge1.integral_stepR_pow e he _ 4 (by norm_num)] at r1 r2
  have hS : ∑ j, cellWidth e j * (u j).re ^ 4 + ∑ j, cellWidth e j * (u j).im ^ 4 ≤
      stepPow 4 e u := by
    rw [← Finset.sum_add_distrib]
    unfold stepPow
    refine Finset.sum_le_sum fun j _ => ?_
    have hc := Bridge1.cellWidth_nonneg he j
    have hn : ‖u j‖ ^ 4 = ((u j).re ^ 2 + (u j).im ^ 2) ^ 2 := by
      rw [← Bridge2.norm_sq_parts]
      ring
    rw [hn, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hc
    nlinarith [sq_nonneg ((u j).re), sq_nonneg ((u j).im)]
  linarith

end

end QueueByStack.Analysis
