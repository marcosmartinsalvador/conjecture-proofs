import conjectures.queue_by_stack.CStep2

/-!
# A primitive of `F_a' · F_c`, part 1: definition, derivative, decay

For jumps `a`, `c` (both with sum `0`) at the same edges `e`, put `F_a = cauchyStep e a`,
`F_c = cauchyStep e c`. The function

`prim e a c z = -(1/π²) ∑ₖ ∑ₗ a k · c l · ∫_0^{e l} (log (z - e k) - log (z - t)) / (t - e k) dt`

is analytic in the upper half-plane with derivative `F_a'(z) · F_c(z)`:
`∂/∂z` of the integrand is `-1 / ((z - e k)(z - t))`, whose integral in `t` from `0` to `e l` is
`(log (z - e l) - log z) / (z - e k)`, and `∑ₗ c l · log z = 0`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

/-- `∫_0^p (log (z - c) - log (z - t)) / (t - c) dt`. -/
def primW (z : ℂ) (c p : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..p,
    (Complex.log (z - (c : ℂ)) - Complex.log (z - (t : ℂ))) / ((t : ℂ) - (c : ℂ))

/-- A primitive of `cauchyStepDeriv e a · cauchyStep e c` in the upper half-plane. -/
def prim (e a c : ι → ℝ) (z : ℂ) : ℂ :=
  -(1 / (Real.pi : ℂ) ^ 2) * ∑ k, ∑ l, (a k : ℂ) * (c l : ℂ) * primW z (e k) (e l)

namespace Prim1

private theorem sub_ne_zero_of_im {w : ℂ} (hw : 0 < w.im) (s : ℝ) : w - (s : ℂ) ≠ 0 := by
  intro h
  have : (w - (s : ℂ)).im = 0 := by rw [h]; simp
  simp at this; linarith

private theorem slit_of_im {w : ℂ} (hw : 0 < w.im) (s : ℝ) : w - (s : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simp; exact hw.ne'

private theorem im_le_norm_sub {w : ℂ} (s : ℝ) : w.im ≤ ‖w - (s : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (w - (s : ℂ))
  simp at h
  exact le_trans (le_abs_self _) h

private theorem hasDerivAt_integrand {w : ℂ} (hw : 0 < w.im) {c t : ℝ} (ht : t ≠ c) :
    HasDerivAt (fun x : ℂ => (Complex.log (x - (c : ℂ)) - Complex.log (x - (t : ℂ))) /
      ((t : ℂ) - (c : ℂ))) (-1 / ((w - (c : ℂ)) * (w - (t : ℂ)))) w := by
  have h1 : HasDerivAt (fun x : ℂ => x - (c : ℂ)) 1 w := (hasDerivAt_id w).sub_const _
  have h2 : HasDerivAt (fun x : ℂ => x - (t : ℂ)) 1 w := (hasDerivAt_id w).sub_const _
  have h := ((h1.clog (slit_of_im hw c)).sub (h2.clog (slit_of_im hw t))).div_const
    ((t : ℂ) - (c : ℂ))
  convert h using 1
  have hc := sub_ne_zero_of_im hw c
  have ht' := sub_ne_zero_of_im hw t
  have htc : (t : ℂ) - (c : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht)
  field_simp
  ring

private theorem integral_deriv {z : ℂ} (hz : 0 < z.im) (c p : ℝ) :
    ∫ t in (0 : ℝ)..p, -1 / ((z - (c : ℂ)) * (z - (t : ℂ))) =
      (Complex.log (z - (p : ℂ)) - Complex.log z) / (z - (c : ℂ)) := by
  have hc := sub_ne_zero_of_im hz c
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) p, HasDerivAt
      (fun t : ℝ => Complex.log (z - (t : ℂ)) / (z - (c : ℂ)))
      (-1 / ((z - (c : ℂ)) * (z - (s : ℂ)))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => z - (t : ℂ)) (-1) s := by
      simpa using ((hasDerivAt_id (s : ℂ)).comp_ofReal (z := s)).const_sub z
    have h := (h1.clog_real (slit_of_im hz s)).div_const (z - (c : ℂ))
    convert h using 1
    have hs := sub_ne_zero_of_im hz s
    field_simp
  have hcont : Continuous (fun t : ℝ => -1 / ((z - (c : ℂ)) * (z - (t : ℂ)))) := by
    have hm : Continuous (fun t : ℝ => (z - (c : ℂ)) * (z - (t : ℂ))) := by fun_prop
    simp_rw [div_eq_mul_inv]
    exact continuous_const.mul (hm.inv₀ fun t => mul_ne_zero hc (sub_ne_zero_of_im hz t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp only [Complex.ofReal_zero, sub_zero]
  ring

theorem hasDerivAt_primW {z : ℂ} (hz : 0 < z.im) (c p : ℝ) :
    HasDerivAt (fun w : ℂ => primW w c p)
      ((Complex.log (z - (p : ℂ)) - Complex.log z) / (z - (c : ℂ))) z := by
  have hz2 : 0 < z.im / 2 := by linarith
  have hball : ∀ w ∈ Metric.ball z (z.im / 2), z.im / 2 < w.im := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := Complex.abs_im_le_norm (w - z)
    rw [Complex.sub_im] at this
    have := neg_abs_le (w.im - z.im)
    linarith
  have hae : ∀ᵐ t : ℝ, t ≠ c := by
    simpa using (Set.countable_singleton c).ae_notMem MeasureTheory.volume
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := p)
    (F := fun w t => (Complex.log (w - (c : ℂ)) - Complex.log (w - (t : ℂ))) /
      ((t : ℂ) - (c : ℂ)))
    (F' := fun w t => -1 / ((w - (c : ℂ)) * (w - (t : ℂ))))
    (bound := fun _ => 1 / (z.im / 2 * (z.im / 2)))
    (s := Metric.ball z (z.im / 2)) (x₀ := z)
    (Metric.ball_mem_nhds z hz2)
    (Filter.Eventually.of_forall fun w => (by fun_prop : Measurable _).aestronglyMeasurable)
    ?_ ((by fun_prop : Measurable _).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
  · rw [← integral_deriv hz c p]
    exact key.2
  · -- integrability at the base point
    refine (intervalIntegrable_const (c := 1 / z.im)).mono_fun
      ((by fun_prop : Measurable _).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    by_cases htc : t = c
    · subst htc; simp; positivity
    · have h := CStep2.norm_log_sub_log_le hz (p := c) (q := t) hz
        (fun s _ => im_le_norm_sub s)
      have hpos : 0 < |t - c| := abs_pos.2 (sub_ne_zero.2 htc)
      rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        div_le_iff₀ hpos, abs_sub_comm t c]
      calc _ ≤ |c - t| / z.im := h
        _ = 1 / z.im * |c - t| := by ring
  · refine Filter.Eventually.of_forall fun t _ w hw => ?_
    have hw' := hball w hw
    have h1 : z.im / 2 ≤ ‖w - (c : ℂ)‖ := le_trans hw'.le (im_le_norm_sub c)
    have h2 : z.im / 2 ≤ ‖w - (t : ℂ)‖ := le_trans hw'.le (im_le_norm_sub t)
    rw [norm_div, norm_neg, norm_one, norm_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul h1 h2 hz2.le (by positivity)
  · filter_upwards [hae] with t ht _ w hw
    exact hasDerivAt_integrand (lt_trans hz2 (hball w hw)) ht

theorem hasDerivAt_prim (e a c : ι → ℝ) (hc : ∑ l, c l = 0) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (prim e a c) (cauchyStepDeriv e a z * cauchyStep e c z) z := by
  have h : HasDerivAt (prim e a c) (-(1 / (Real.pi : ℂ) ^ 2) * ∑ k, ∑ l, (a k : ℂ) * (c l : ℂ) *
      ((Complex.log (z - (e l : ℂ)) - Complex.log z) / (z - (e k : ℂ)))) z := by
    unfold prim
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.fun_sum
    intro l _
    exact (hasDerivAt_primW hz (e k) (e l)).const_mul _
  convert h using 1
  have hc' : ∑ l, (c l : ℂ) = 0 := by exact_mod_cast hc
  have hsplit : ∀ k l, (a k : ℂ) * (c l : ℂ) *
      ((Complex.log (z - (e l : ℂ)) - Complex.log z) / (z - (e k : ℂ))) =
      (a k : ℂ) / (z - (e k : ℂ)) * ((c l : ℂ) * Complex.log (z - (e l : ℂ))) -
      (a k : ℂ) / (z - (e k : ℂ)) * Complex.log z * (c l : ℂ) := by
    intro k l; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hc', mul_zero,
    Finset.sum_const_zero, sub_zero, ← Finset.sum_mul]
  unfold cauchyStepDeriv cauchyStep
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : I * I = -1 := Complex.I_mul_I
  field_simp
  linear_combination (∑ k, (a k : ℂ) / (z - (e k : ℂ))) *
    (∑ l, (c l : ℂ) * Complex.log (z - (e l : ℂ))) * hI

theorem deriv_prim (e a c : ι → ℝ) (hc : ∑ l, c l = 0) {z : ℂ} (hz : 0 < z.im) :
    deriv (prim e a c) z = cauchyStepDeriv e a z * cauchyStep e c z :=
  (hasDerivAt_prim e a c hc hz).deriv

/-- `‖primW z c p‖ ≤ |p| · 2 / ‖z‖` for `z` in the upper half-plane with
`‖z‖ ≥ 2 (|c| + |p|)`. -/
theorem norm_primW_le {z : ℂ} (hz : 0 < z.im) {c p : ℝ} (hzc : 2 * (|c| + |p|) ≤ ‖z‖) :
    ‖primW z c p‖ ≤ |p| * (2 / ‖z‖) := by
  unfold primW
  have hz0 : 0 < ‖z‖ := by
    apply norm_pos_iff.2
    intro h; rw [h] at hz; simp at hz
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p)
    (C := 2 / ‖z‖)
    (f := fun t : ℝ => (Complex.log (z - (c : ℂ)) - Complex.log (z - (t : ℂ))) /
      ((t : ℂ) - (c : ℂ))) ?_
  · rw [sub_zero] at this; linarith
  intro t ht
  have ht' : t ∈ Set.uIcc (0 : ℝ) p := Set.uIoc_subset_uIcc ht
  have htp : |t| ≤ |p| := by
    rcases Set.mem_uIcc.1 ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le]; constructor <;> linarith [abs_nonneg p, le_abs_self p, neg_abs_le p]
    · rw [abs_le]; constructor <;> linarith [abs_nonneg p, le_abs_self p, neg_abs_le p]
  by_cases htc : t = c
  · subst htc; simp; positivity
  · have h := CStep2.norm_log_sub_log_le_far hz (p := c) (q := t)
      (by linarith [abs_nonneg p]) (by linarith [abs_nonneg c])
    have hpos : 0 < |t - c| := abs_pos.2 (sub_ne_zero.2 htc)
    rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ hpos, abs_sub_comm t c]
    linarith

theorem decays_prim (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0) :
    Decays (prim e a c) := by
  obtain ⟨Ca, Ra, hCa, hRa, Ha⟩ := CStep2.cauchyStep_decay e a ha
  obtain ⟨Cc, Rc, hCc, hRc, Hc⟩ := CStep2.cauchyStep_decay e c hc
  set E : ℝ := ∑ k, |e k| with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => abs_nonneg _
  have he : ∀ k, |e k| ≤ E := fun k =>
    Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  set M : ℝ := ∑ k, ∑ l, |a k| * |c l| * |e l| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by positivity
  refine ⟨fun z hz => (hasDerivAt_prim e a c hc hz).differentiableAt.differentiableWithinAt,
    2 * M + Ca * Cc, max (max Ra Rc) (4 * E + 1), by positivity,
    le_trans hRa (le_trans (le_max_left _ _) (le_max_left _ _)), fun z hz hR => ?_⟩
  have hRa' : Ra ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRc' : Rc ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRE : 4 * E + 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hR
  have hz1 : 1 ≤ ‖z‖ := le_trans hRa hRa'
  have hz0 : 0 < ‖z‖ := by linarith
  constructor
  · have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hterm : ∀ k l, ‖(a k : ℂ) * (c l : ℂ) * primW z (e k) (e l)‖ ≤
        |a k| * |c l| * |e l| * (2 / ‖z‖) := by
      intro k l
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_assoc (|a k| * |c l|)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply norm_primW_le hz
      linarith [he k, he l]
    have hsum : ‖∑ k, ∑ l, (a k : ℂ) * (c l : ℂ) * primW z (e k) (e l)‖ ≤ M * (2 / ‖z‖) := by
      calc _ ≤ ∑ k, ‖∑ l, (a k : ℂ) * (c l : ℂ) * primW z (e k) (e l)‖ := norm_sum_le _ _
        _ ≤ ∑ k, ∑ l, |a k| * |c l| * |e l| * (2 / ‖z‖) := by
          apply Finset.sum_le_sum; intro k _
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => hterm k l)
        _ = M * (2 / ‖z‖) := by rw [hM, Finset.sum_mul]; simp_rw [Finset.sum_mul]
    unfold prim
    rw [norm_mul, norm_neg, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have h1 : 1 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hpi
    have h2 : 0 ≤ M * (2 / ‖z‖) := by positivity
    calc _ ≤ 1 * (M * (2 / ‖z‖)) :=
          mul_le_mul h1 hsum (norm_nonneg _) zero_le_one
      _ = 2 * M / ‖z‖ := by ring
      _ ≤ (2 * M + Ca * Cc) / ‖z‖ := by
          apply div_le_div_of_nonneg_right _ hz0.le; nlinarith [mul_nonneg hCa hCc]
  · rw [deriv_prim e a c hc hz, norm_mul]
    obtain ⟨-, hA⟩ := Ha z hz hRa'
    obtain ⟨hC, -⟩ := Hc z hz hRc'
    have hC' : ‖cauchyStep e c z‖ ≤ Cc := le_trans hC (div_le_self hCc hz1)
    calc _ ≤ Ca / ‖z‖ ^ 2 * Cc := mul_le_mul hA hC' (norm_nonneg _) (by positivity)
      _ = Ca * Cc / ‖z‖ ^ 2 := by ring
      _ ≤ (2 * M + Ca * Cc) / ‖z‖ ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity); linarith

end Prim1

end

end QueueByStack.Analysis
