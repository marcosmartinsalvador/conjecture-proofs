import conjectures.queue_by_stack.CStep3

/-!
# M. Riesz's argument, part 1: the integral of `(g + iHg)^n` vanishes for `n = 2, 4`

Write `F = cauchyStep e a` (with `∑ a = 0`). `F^n` is analytic in the upper half-plane and
`O(1/|z|²)` far out, so `∫ F(x+iε)^n dx = 0` for every `ε > 0` (`integral_line_eq_zero`).
Let `ε → 0` along `ε = 1/(m+1)`: `F(x+iε) → stepR + i hilbR` for every `x` that is not an
edge, and `‖F(x+iε)^n‖ ≤ G(x)^n` with `G^n` integrable (`cauchyStep_dominated`), so by
dominated convergence `∫ (stepR + i hilbR)^n dx = 0`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

namespace Riesz1

/-- The boundary values along the sequence of heights `1/(m+1)`. -/
theorem tendsto_boundary_seq (e a : ι → ℝ) (ha : ∑ k, a k = 0) {x : ℝ} (hx : ∀ k, x ≠ e k) :
    Filter.Tendsto
      (fun m : ℕ => cauchyStep e a ((x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * I))
      Filter.atTop (nhds ((stepR e a x : ℂ) + I * (hilbR e a x : ℂ))) := by
  have h1 : Filter.Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1) : ℝ)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun m => ?_⟩
    simp only [Set.mem_Ioi]
    positivity
  have h2 := (CStep1.tendsto_cauchyStep e a hx).comp h1
  rw [CStep1.cauchyStep_ofReal e a ha hx] at h2
  exact h2

/-- The boundary function is bounded by the same `G` (almost everywhere). -/
theorem boundary_dominated (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
      MeasureTheory.Integrable (fun x => G x ^ 2) ∧
      MeasureTheory.Integrable (fun x => G x ^ 4) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : ℝ, (∀ k, x ≠ e k) →
        ‖cauchyStep e a ((x : ℂ) + (ε : ℂ) * I)‖ ≤ G x) ∧
      ∀ x : ℝ, (∀ k, x ≠ e k) → ‖(stepR e a x : ℂ) + I * (hilbR e a x : ℂ)‖ ≤ G x := by
  obtain ⟨G, hGm, hG0, hG2, hG4, hb⟩ := CStep3.cauchyStep_dominated e a ha
  refine ⟨G, hGm, hG0, hG2, hG4, hb, fun x hx => ?_⟩
  have ht := (tendsto_boundary_seq e a ha hx).norm
  refine le_of_tendsto' ht fun m => hb _ (by positivity) ?_ x hx
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
  linarith

private theorem integrable_hilbR_pow (e a : ι → ℝ) (ha : ∑ k, a k = 0) (n : ℕ)
    (hn : n = 2 ∨ n = 4) : MeasureTheory.Integrable (fun x => hilbR e a x ^ n) := by
  obtain ⟨G, _, _, hG2, hG4, _, hb⟩ := boundary_dominated e a ha
  have hGn : MeasureTheory.Integrable (fun x => G x ^ n) := by
    rcases hn with rfl | rfl
    · exact hG2
    · exact hG4
  refine hGn.mono' ((CStep1.measurable_hilbR e a).pow_const n).aestronglyMeasurable ?_
  filter_upwards [CStep1.ae_ne_edges e] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine le_trans ?_ (hb x hx)
  have := Complex.abs_im_le_norm ((stepR e a x : ℂ) + I * (hilbR e a x : ℂ))
  simpa using this

private theorem pow_decay (e a : ι → ℝ) (ha : ∑ k, a k = 0) (n : ℕ) (hn : n = 2 ∨ n = 4) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ →
      ‖(fun z => cauchyStep e a z ^ n) z‖ ≤ C / ‖z‖ ^ 2 := by
  have D := CStep2.decays_cauchyStep e a ha
  rcases hn with rfl | rfl
  · obtain ⟨C, R, hC, hb⟩ := HPlane1.decays_mul_bound D D
    exact ⟨C, R, hC, fun z hz hR => by show ‖cauchyStep e a z ^ 2‖ ≤ _; rw [pow_two]; exact hb z hz hR⟩
  · obtain ⟨C, R, hC, hb⟩ := HPlane1.decays_mul_bound (HPlane1.decays_mul D D) (HPlane1.decays_mul D D)
    refine ⟨C, R, hC, fun z hz hR => ?_⟩
    have h4 : cauchyStep e a z ^ 4 =
        (cauchyStep e a z * cauchyStep e a z) * (cauchyStep e a z * cauchyStep e a z) := by ring
    simp only [h4]
    exact hb z hz hR

theorem integrable_hilbR_sq (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    MeasureTheory.Integrable (fun x => hilbR e a x ^ 2) := by
  exact integrable_hilbR_pow e a ha 2 (Or.inl rfl)

theorem integrable_hilbR_four (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    MeasureTheory.Integrable (fun x => hilbR e a x ^ 4) := by
  exact integrable_hilbR_pow e a ha 4 (Or.inr rfl)

theorem boundary_pow_integral (e a : ι → ℝ) (ha : ∑ k, a k = 0) (n : ℕ) (hn : n = 2 ∨ n = 4) :
    MeasureTheory.Integrable
        (fun x : ℝ => ((stepR e a x : ℂ) + I * (hilbR e a x : ℂ)) ^ n) ∧
      ∫ x : ℝ, ((stepR e a x : ℂ) + I * (hilbR e a x : ℂ)) ^ n = 0 := by
  obtain ⟨G, _, _, hG2, hG4, hbε, hb⟩ := boundary_dominated e a ha
  have hGn : MeasureTheory.Integrable (fun x => G x ^ n) := by
    rcases hn with rfl | rfl
    · exact hG2
    · exact hG4
  have hbm : Measurable (fun x : ℝ => (stepR e a x : ℂ) + I * (hilbR e a x : ℂ)) :=
    (Complex.measurable_ofReal.comp (CStep1.measurable_stepR e a)).add
      (measurable_const.mul (Complex.measurable_ofReal.comp (CStep1.measurable_hilbR e a)))
  have hψ : DifferentiableOn ℂ (fun z => cauchyStep e a z ^ n) {z : ℂ | 0 < z.im} :=
    (CStep1.differentiableOn_cauchyStep e a).pow n
  have hε : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hε1 : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
    linarith
  have hzero : ∀ m : ℕ,
      ∫ x : ℝ, cauchyStep e a ((x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * I) ^ n = 0 := fun m =>
    (HPlane1.integral_line_eq_zero (ψ := fun z => cauchyStep e a z ^ n) (hε m) hψ
      (pow_decay e a ha n hn)).2
  have hlim : Filter.Tendsto
      (fun m : ℕ => ∫ x : ℝ, cauchyStep e a ((x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * I) ^ n)
      Filter.atTop
      (nhds (∫ x : ℝ, ((stepR e a x : ℂ) + I * (hilbR e a x : ℂ)) ^ n)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => G x ^ n)
    · intro m
      exact (HPlane1.continuous_line hψ (hε m)).aestronglyMeasurable
    · exact hGn
    · intro m
      filter_upwards [CStep1.ae_ne_edges e] with x hx
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbε _ (hε m) (hε1 m) x hx) n
    · filter_upwards [CStep1.ae_ne_edges e] with x hx
      exact ((continuous_pow n).tendsto _).comp (tendsto_boundary_seq e a ha hx)
  simp only [hzero] at hlim
  refine ⟨?_, (tendsto_nhds_unique tendsto_const_nhds hlim).symm⟩
  refine hGn.mono' (hbm.pow_const n).aestronglyMeasurable ?_
  filter_upwards [CStep1.ae_ne_edges e] with x hx
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x hx) n

end Riesz1

end

end QueueByStack.Analysis
