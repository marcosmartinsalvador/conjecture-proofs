import conjectures.queue_by_stack.HPlane1

/-!
# The analytic function of a step function, part 1: definitions, derivative, boundary values

Data: finitely many real points `e k` (the edges) and real numbers `a k` (the jumps), with
`∑ a = 0`.

* `stepR e a x = ∑_{e k ≤ x} a k`: the step function with jump `a k` at `e k`.
* `hilbR e a x = (1/π) ∑ a k log |x - e k|`: its Hilbert transform.
* `cauchyStep e a z = (i/π) ∑ a k log (z - e k)`: analytic in the upper half-plane; on the
  real line (away from the edges) it equals `stepR + i · hilbR`, with Mathlib's principal
  branch `Complex.log` (so `log (negative real) = log |·| + iπ`).
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The step function with jump `a k` at the point `e k`. -/
def stepR (e a : ι → ℝ) (x : ℝ) : ℝ := ∑ k, if e k ≤ x then a k else 0

/-- The Hilbert transform of `stepR e a`, by its closed formula. -/
def hilbR (e a : ι → ℝ) (x : ℝ) : ℝ := 1 / Real.pi * ∑ k, a k * Real.log |x - e k|

/-- `(i/π) ∑ a k log (z - e k)`. -/
def cauchyStep (e a : ι → ℝ) (z : ℂ) : ℂ :=
  I / (Real.pi : ℂ) * ∑ k, (a k : ℂ) * Complex.log (z - (e k : ℂ))

/-- The derivative of `cauchyStep`: `(i/π) ∑ a k / (z - e k)`. -/
def cauchyStepDeriv (e a : ι → ℝ) (z : ℂ) : ℂ :=
  I / (Real.pi : ℂ) * ∑ k, (a k : ℂ) / (z - (e k : ℂ))

namespace CStep1

theorem hasDerivAt_cauchyStep (e a : ι → ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (cauchyStep e a) (cauchyStepDeriv e a z) z := by
  unfold cauchyStep cauchyStepDeriv
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  have h1 : HasDerivAt (fun y : ℂ => y - (e k : ℂ)) 1 z := (hasDerivAt_id z).sub_const _
  have hs : z - (e k : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp; exact hz.ne'
  have := (h1.clog hs).const_mul (a k : ℂ)
  convert this using 1
  ring

theorem differentiableOn_cauchyStep (e a : ι → ℝ) :
    DifferentiableOn ℂ (cauchyStep e a) {z : ℂ | 0 < z.im} := fun _ hz =>
  (hasDerivAt_cauchyStep e a hz).differentiableAt.differentiableWithinAt

theorem deriv_cauchyStep (e a : ι → ℝ) {z : ℂ} (hz : 0 < z.im) :
    deriv (cauchyStep e a) z = cauchyStepDeriv e a z :=
  (hasDerivAt_cauchyStep e a hz).deriv

/-- Almost every real number is different from all the edges. -/
theorem ae_ne_edges (e : ι → ℝ) : ∀ᵐ x : ℝ, ∀ k, x ≠ e k := by
  rw [MeasureTheory.ae_all_iff]
  intro k
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
  have : {x : ℝ | x ≠ e k}ᶜ = {e k} := by ext; simp
  rw [this, Real.volume_singleton]

theorem measurable_stepR (e a : ι → ℝ) : Measurable (stepR e a) := by
  unfold stepR
  apply Finset.measurable_sum
  intro k _
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

theorem measurable_hilbR (e a : ι → ℝ) : Measurable (hilbR e a) := by
  unfold hilbR
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact (Real.measurable_log.comp ((measurable_id.sub_const _).abs)).const_mul _
private theorem term_ofReal (a x e : ℝ) (hx : x ≠ e) :
    I / (Real.pi : ℂ) * ((a : ℂ) * Complex.log ((x : ℂ) - (e : ℂ))) =
      ((-(if x < e then a else 0) : ℝ) : ℂ) + I * ((1 / Real.pi * (a * Real.log |x - e|) : ℝ) : ℂ) := by
  have hr : ((x : ℂ) - (e : ℂ)) = ((x - e : ℝ) : ℂ) := by push_cast; ring
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hr, Complex.log, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Complex.arg_ofReal_of_neg (by linarith), if_pos h]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · rw [Complex.arg_ofReal_of_nonneg (by linarith), if_neg (by linarith)]
    push_cast
    field_simp
    ring

/-- Boundary values: on the real line, away from the edges, `cauchyStep = stepR + i hilbR`. -/
theorem cauchyStep_ofReal (e a : ι → ℝ) (ha : ∑ k, a k = 0) {x : ℝ} (hx : ∀ k, x ≠ e k) :
    cauchyStep e a (x : ℂ) = (stepR e a x : ℂ) + I * (hilbR e a x : ℂ) := by
  have hs : stepR e a x = ∑ k, (-(if x < e k then a k else 0)) := by
    have : stepR e a x - ∑ k, (-(if x < e k then a k else 0)) = ∑ k, a k := by
      unfold stepR
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : e k ≤ x
      · rw [if_pos h, if_neg (by linarith)]; ring
      · rw [if_neg h, if_pos (by linarith)]; ring
    linarith
  unfold cauchyStep
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => term_ofReal (a k) x (e k) (hx k)),
    Finset.sum_add_distrib, ← Finset.mul_sum, hs, hilbR, Finset.mul_sum]
  push_cast
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]

/-- The boundary values are limits from above. -/
theorem tendsto_cauchyStep (e a : ι → ℝ) {x : ℝ} (hx : ∀ k, x ≠ e k) :
    Filter.Tendsto (fun ε : ℝ => cauchyStep e a ((x : ℂ) + (ε : ℂ) * I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cauchyStep e a (x : ℂ))) := by
  unfold cauchyStep
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro k _
  apply Filter.Tendsto.const_mul
  have hw : ContinuousWithinAt Complex.log {z : ℂ | 0 ≤ z.im} ((x : ℂ) - (e k : ℂ)) := by
    rcases lt_or_gt_of_ne (hx k) with h | h
    · apply Complex.continuousWithinAt_log_of_re_neg_of_im_zero
      · simp; linarith
      · simp
    · apply ContinuousAt.continuousWithinAt
      apply continuousAt_clog
      rw [mem_slitPlane_iff]; left; simp; linarith
  have hg : Filter.Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I - (e k : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin ((x : ℂ) - (e k : ℂ)) {z : ℂ | 0 ≤ z.im}) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hc : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I - (e k : ℂ)) := by fun_prop
      have := hc.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_setOf_eq, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
      simp only [Set.mem_Ioi] at hε
      linarith
  exact hw.tendsto.comp hg

/-- `stepR` vanishes outside a bounded set, and is bounded. -/
theorem stepR_bounded (e a : ι → ℝ) : ∃ M : ℝ, ∀ x, |stepR e a x| ≤ M := by
  refine ⟨∑ k, |a k|, fun x => ?_⟩
  unfold stepR
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs <;> simp

theorem stepR_support (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ∃ R : ℝ, ∀ x, R ≤ |x| → stepR e a x = 0 := by
  refine ⟨1 + ∑ k, |e k|, fun x hx => ?_⟩
  have he : ∀ k, |e k| ≤ ∑ k, |e k| := fun k =>
    Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  unfold stepR
  rcases le_abs'.1 hx with h | h
  · rw [Finset.sum_eq_zero]
    intro k _
    have := he k
    have := neg_abs_le (e k)
    rw [if_neg (by linarith)]
  · rw [← ha]
    apply Finset.sum_congr rfl
    intro k _
    have := he k
    have := le_abs_self (e k)
    rw [if_pos (by linarith)]

theorem integrable_stepR_pow (e a : ι → ℝ) (ha : ∑ k, a k = 0) (n : ℕ) (hn : n ≠ 0) :
    MeasureTheory.Integrable (fun x => stepR e a x ^ n) := by
  obtain ⟨M, hM⟩ := stepR_bounded e a
  obtain ⟨R, hR⟩ := stepR_support e a ha
  have hg : MeasureTheory.Integrable ((Set.Icc (-|R|) |R|).indicator (fun _ => M ^ n)) := by
    apply MeasureTheory.IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact MeasureTheory.integrableOn_const (by simp)
  apply MeasureTheory.Integrable.mono' hg
  · exact ((measurable_stepR e a).pow_const n).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Set.Icc (-|R|) |R|
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM x) n
    · rw [Set.indicator_of_notMem hx]
      have h1 : R ≤ |x| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · have := le_abs_self R
          rw [abs_of_neg (by linarith [abs_nonneg R])]; linarith
        · have := le_abs_self R
          rw [abs_of_pos (by linarith [abs_nonneg R])]; linarith
      rw [hR x h1, zero_pow hn, norm_zero]
end CStep1

end

end QueueByStack.Analysis
