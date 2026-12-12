import conjectures.queue_by_stack.CStep1

/-!
# The analytic function of a step function, part 2: decay at infinity

When `∑ a = 0`, `cauchyStep e a z = (i/π) ∑ a k (log (z - e k) - log z)` and
`log (z - e) - log z = -∫_0^e ds / (z - s)`, so `|cauchyStep| ≤ C/|z|` for large `|z|` in the
upper half-plane. In the same way `cauchyStepDeriv = (i/π) ∑ a k e k / (z (z - e k))` is
`O(1/|z|²)`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

namespace CStep2

private theorem ne_of_im_pos {z : ℂ} (hz : 0 < z.im) (s : ℝ) : z - (s : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- For `z` in the upper half-plane and real `p`, `q`: `log (z - p) - log (z - q)` is the
integral of `1 / (z - s)` over `s` between `p` and `q`, so if `‖z - s‖ ≥ δ > 0` there, then
`‖log (z - p) - log (z - q)‖ ≤ |p - q| / δ`. -/
theorem norm_log_sub_log_le {z : ℂ} (hz : 0 < z.im) {p q δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s ∈ Set.uIcc p q, δ ≤ ‖z - (s : ℂ)‖) :
    ‖Complex.log (z - (p : ℂ)) - Complex.log (z - (q : ℂ))‖ ≤ |p - q| / δ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Complex.log (z - (t : ℂ)))
      (-1 / (z - (s : ℂ))) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => z - (t : ℂ)) (-1) s := by
      have := ((hasDerivAt_id s).ofReal_comp).const_sub z
      simpa using this
    have hs : z - (s : ℂ) ∈ slitPlane := by
      rw [mem_slitPlane_iff]; right; simp; exact hz.ne'
    exact h1.clog_real hs
  have hc : ContinuousOn (fun s : ℝ => -1 / (z - (s : ℂ))) (Set.uIcc q p) := by
    have hcc : Continuous (fun s : ℝ => -1 / (z - (s : ℂ))) :=
      Continuous.div (f := fun _ : ℝ => (-1 : ℂ)) (g := fun s : ℝ => z - (s : ℂ))
        continuous_const (continuous_const.sub Complex.continuous_ofReal)
        (fun s => ne_of_im_pos hz s)
    exact hcc.continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable)
  rw [← hint]
  have hb : ∀ s ∈ Set.uIoc q p, ‖-1 / (z - (s : ℂ))‖ ≤ 1 / δ := by
    intro s hs
    have hs' : s ∈ Set.uIcc p q := by
      rw [Set.uIcc_comm]; exact Set.uIoc_subset_uIcc hs
    have h2 := h s hs'
    rw [norm_div, norm_neg, norm_one]
    exact one_div_le_one_div_of_le hδ h2
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  calc _ ≤ 1 / δ * |p - q| := this
    _ = |p - q| / δ := by ring

/-- The same far from the origin: if `‖z‖ ≥ 2 max (|p|, |q|)` the bound is
`|p - q| · 2 / ‖z‖`. -/
theorem norm_log_sub_log_le_far {z : ℂ} (hz : 0 < z.im) {p q : ℝ} (hp : 2 * |p| ≤ ‖z‖)
    (hq : 2 * |q| ≤ ‖z‖) :
    ‖Complex.log (z - (p : ℂ)) - Complex.log (z - (q : ℂ))‖ ≤ |p - q| * (2 / ‖z‖) := by
  have hz0 : 0 < ‖z‖ := by
    apply norm_pos_iff.2
    intro h; rw [h] at hz; simp at hz
  have hδ : 0 < ‖z‖ / 2 := by linarith
  have key := norm_log_sub_log_le hz hδ (p := p) (q := q) (by
    intro s hs
    have hs2 : 2 * |s| ≤ ‖z‖ := by
      have hp' := abs_le.1 (show |p| ≤ ‖z‖ / 2 by linarith)
      have hq' := abs_le.1 (show |q| ≤ ‖z‖ / 2 by linarith)
      have : |s| ≤ ‖z‖ / 2 := by
        rw [abs_le]
        rcases Set.mem_uIcc.1 hs with h | h <;> constructor <;> linarith [h.1, h.2]
      linarith
    have := norm_sub_norm_le z (s : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith)
  calc _ ≤ |p - q| / (‖z‖ / 2) := key
    _ = |p - q| * (2 / ‖z‖) := by field_simp

theorem cauchyStep_decay (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ 1 ≤ R₀ ∧ ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ →
      ‖cauchyStep e a z‖ ≤ C / ‖z‖ ∧ ‖cauchyStepDeriv e a z‖ ≤ C / ‖z‖ ^ 2 := by
  set M : ℝ := ∑ k, |a k| * |e k| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hE0 : 0 ≤ ∑ k, |e k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have he : ∀ k, |e k| ≤ ∑ k, |e k| := fun k =>
    Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have hsum0 : ∀ w : ℂ, ∑ k, (a k : ℂ) * w = 0 := by
    intro w
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ha]
    simp
  have hIπ : ‖I / (Real.pi : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  refine ⟨2 * M, 1 + 2 * ∑ k, |e k|, by linarith, by linarith, fun z hz hR => ?_⟩
  have hz0 : 0 < ‖z‖ := by
    apply norm_pos_iff.2
    intro h; rw [h] at hz; simp at hz
  have hzz : z ≠ 0 := norm_pos_iff.1 hz0
  have hek : ∀ k, 2 * |e k| ≤ ‖z‖ := fun k => by linarith [he k]
  have hfar : ∀ k, ‖z‖ / 2 ≤ ‖z - (e k : ℂ)‖ := by
    intro k
    have := norm_sub_norm_le z (e k : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith [hek k]
  constructor
  · have e1 : cauchyStep e a z = I / (Real.pi : ℂ) *
        ∑ k, (a k : ℂ) * (Complex.log (z - (e k : ℂ)) - Complex.log (z - ((0 : ℝ) : ℂ))) := by
      unfold cauchyStep
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, hsum0, sub_zero]
    have hterm : ∀ k, ‖(a k : ℂ) * (Complex.log (z - (e k : ℂ)) - Complex.log (z - ((0 : ℝ) : ℂ)))‖
        ≤ |a k| * |e k| * (2 / ‖z‖) := by
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := norm_log_sub_log_le_far hz (hek k) (q := 0) (by simp)
      simpa using this
    rw [e1, norm_mul]
    calc _ ≤ 1 * ∑ k, |a k| * |e k| * (2 / ‖z‖) := by
          apply mul_le_mul hIπ _ (norm_nonneg _) zero_le_one
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
      _ = 2 * M / ‖z‖ := by rw [← Finset.sum_mul, hM]; ring
  · have e1 : cauchyStepDeriv e a z = I / (Real.pi : ℂ) *
        ∑ k, (a k : ℂ) * (1 / (z - (e k : ℂ)) - 1 / z) := by
      unfold cauchyStepDeriv
      congr 1
      rw [Finset.sum_congr rfl (fun k _ => mul_sub (a k : ℂ) _ _), Finset.sum_sub_distrib,
        hsum0, sub_zero]
      simp only [mul_one_div]
    have hterm : ∀ k, ‖(a k : ℂ) * (1 / (z - (e k : ℂ)) - 1 / z)‖
        ≤ |a k| * |e k| * (2 / ‖z‖ ^ 2) := by
      intro k
      have hze : z - (e k : ℂ) ≠ 0 := ne_of_im_pos hz (e k)
      have hid : 1 / (z - (e k : ℂ)) - 1 / z = (e k : ℂ) / (z * (z - (e k : ℂ))) := by
        field_simp
        ring
      rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc |e k| / (‖z‖ * ‖z - (e k : ℂ)‖) ≤ |e k| / (‖z‖ * (‖z‖ / 2)) := by
            apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left (hfar k) hz0.le
        _ = |e k| * (2 / ‖z‖ ^ 2) := by field_simp
    rw [e1, norm_mul]
    calc _ ≤ 1 * ∑ k, |a k| * |e k| * (2 / ‖z‖ ^ 2) := by
          apply mul_le_mul hIπ _ (norm_nonneg _) zero_le_one
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
      _ = 2 * M / ‖z‖ ^ 2 := by rw [← Finset.sum_mul, hM]; ring

theorem decays_cauchyStep (e a : ι → ℝ) (ha : ∑ k, a k = 0) : Decays (cauchyStep e a) := by
  obtain ⟨C, R₀, hC, hR, H⟩ := cauchyStep_decay e a ha
  refine ⟨CStep1.differentiableOn_cauchyStep e a, C, R₀, hC, hR, fun z hz hz' => ?_⟩
  rw [CStep1.deriv_cauchyStep e a hz]
  exact H z hz hz'

end CStep2

end

end QueueByStack.Analysis
