import conjectures.queue_by_stack.Prim1

/-!
# A primitive of `F_a' · F_c`, part 2: the imaginary part of `primW` on the real line

For real `x ≠ c`, as `ε → 0+`,

`Im primW (x + iε) c p → π ∫_0^p ([x < c] - [x < t]) / (t - c) dt`,

because `Im (log (x - c + iε) - log (x - t + iε)) = arg (x - c + iε) - arg (x - t + iε)` tends
to `π ([x < c] - [x < t])` for `t ≠ x`, boundedly: for `t` near `c` the quotient is at most
`2 / |x - c|` in absolute value (the difference of logarithms is `∫ ds / (z - s)` over `s`
between `c` and `t`), and for `|t - c| ≥ |x - c| / 2` it is at most `2π / |x - c|`.

The limit integral is elementary. The integrand vanishes unless `t` and `c` are on opposite
sides of `x`:
* if `x < c` it is `[t ≤ x] / (t - c)`, with primitive `log |min t x - c|`;
* if `c < x` it is `-[x < t] / (t - c)`, with primitive `-log |max t x - c|`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

namespace Prim2

open MeasureTheory

/-- The limit of `Im primW (x + iε) c p / π` as `ε → 0+`, in closed form. -/
def limW (x c p : ℝ) : ℝ :=
  if x < c then Real.log |min p x - c| - Real.log |min 0 x - c|
  else -(Real.log |max p x - c| - Real.log |max 0 x - c|)

private lemma intervalIntegrable_of_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f volume) (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have h1 : IntervalIntegrable (fun _ : ℝ => M) volume a b := intervalIntegrable_const
  refine h1.mono_fun hf.restrict (Filter.Eventually.of_forall fun t => ?_)
  have := hM t
  simp only [Real.norm_eq_abs]
  exact this.trans (le_abs_self M)

private lemma integrand_meas (x c : ℝ) :
    Measurable (fun t : ℝ => ((if x < c then (1 : ℝ) else 0) - (if x < t then 1 else 0)) / (t - c)) := by
  apply Measurable.div _ (measurable_id.sub_const c)
  apply measurable_const.sub
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

private lemma integrand_bound (x c : ℝ) (hxc : x ≠ c) (t : ℝ) :
    ‖((if x < c then (1 : ℝ) else 0) - (if x < t then 1 else 0)) / (t - c)‖ ≤ 1 / |x - c| := by
  have hd : 0 < |x - c| := abs_pos.2 (sub_ne_zero.2 hxc)
  rw [Real.norm_eq_abs]
  by_cases h1 : x < c <;> by_cases h2 : x < t <;> simp only [h1, h2, ite_true, ite_false]
  · simp only [sub_self, zero_div, abs_zero]; positivity
  · rw [abs_div, abs_sub_comm x c, abs_of_pos (sub_pos.2 h1)]
    have : c - x ≤ |t - c| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    simp only [sub_zero, abs_one]
    exact one_div_le_one_div_of_le (by linarith) this
  · have hcx : c < x := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hxc)
    rw [abs_div, abs_of_pos (sub_pos.2 hcx)]
    have : x - c ≤ |t - c| := by
      rw [abs_of_pos (by linarith)]; linarith
    simp only [zero_sub, abs_neg, abs_one]
    exact one_div_le_one_div_of_le (by linarith) this
  · simp only [sub_self, zero_div, abs_zero]; positivity

private lemma integrand_ii (x c : ℝ) (hxc : x ≠ c) (a b : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => ((if x < c then (1 : ℝ) else 0) - (if x < t then 1 else 0)) / (t - c))
      volume a b :=
  intervalIntegrable_of_bound (integrand_meas x c).aestronglyMeasurable _
    (integrand_bound x c hxc) a b

theorem integral_indicator_div (x c p : ℝ) (hxc : x ≠ c) :
    ∫ t in (0 : ℝ)..p, ((if x < c then (1 : ℝ) else 0) - (if x < t then 1 else 0)) / (t - c) =
      limW x c p := by
  by_cases h : x < c
  · have key := integral_eq_of_hasDerivAt_off_countable
      (fun t => Real.log (min t x - c))
      (fun t : ℝ => ((if x < c then (1 : ℝ) else 0) - (if x < t then 1 else 0)) / (t - c))
      (a := 0) (b := p) (s := {x}) (Set.countable_singleton x) ?_ ?_ (integrand_ii x c hxc 0 p)
    · rw [key, limW, if_pos h, Real.log_abs, Real.log_abs]
    · intro t _
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.log (by fun_prop)
      have : min t x ≤ x := min_le_right _ _
      linarith
    · intro t ht
      have htx : t ≠ x := ht.2
      rcases lt_or_gt_of_ne htx with h1 | h1
      · have hev : (fun t => Real.log (min t x - c)) =ᶠ[nhds t] fun t => Real.log (t - c) := by
          filter_upwards [Iio_mem_nhds h1] with u hu
          rw [min_eq_left (le_of_lt hu)]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        have hne : t - c ≠ 0 := by linarith
        have := ((hasDerivAt_id t).sub_const c).log hne
        simp only [if_pos h, if_neg (not_lt.2 h1.le)]
        simpa [one_div] using this
      · have hev : (fun t => Real.log (min t x - c)) =ᶠ[nhds t] fun _ => Real.log (x - c) := by
          filter_upwards [Ioi_mem_nhds h1] with u hu
          rw [min_eq_right (le_of_lt hu)]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        simp only [if_pos h, if_pos h1, sub_self, zero_div]
        exact hasDerivAt_const _ _
  · have hcx : c < x := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hxc)
    have key := integral_eq_of_hasDerivAt_off_countable
      (fun t => -Real.log (max t x - c))
      (fun t : ℝ => ((if x < c then (1 : ℝ) else 0) - (if x < t then 1 else 0)) / (t - c))
      (a := 0) (b := p) (s := {x}) (Set.countable_singleton x) ?_ ?_ (integrand_ii x c hxc 0 p)
    · rw [key, limW, if_neg h, Real.log_abs, Real.log_abs]
      ring
    · intro t _
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.neg
      apply ContinuousAt.log (by fun_prop)
      have : x ≤ max t x := le_max_right _ _
      linarith
    · intro t ht
      have htx : t ≠ x := ht.2
      rcases lt_or_gt_of_ne htx with h1 | h1
      · have hev : (fun t => -Real.log (max t x - c)) =ᶠ[nhds t] fun _ => -Real.log (x - c) := by
          filter_upwards [Iio_mem_nhds h1] with u hu
          rw [max_eq_right (le_of_lt hu)]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        simp only [if_neg h, if_neg (not_lt.2 h1.le), sub_self, zero_div]
        exact hasDerivAt_const _ _
      · have hev : (fun t => -Real.log (max t x - c)) =ᶠ[nhds t] fun t => -Real.log (t - c) := by
          filter_upwards [Ioi_mem_nhds h1] with u hu
          rw [max_eq_left (le_of_lt hu)]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        have hne : t - c ≠ 0 := by linarith
        have := (((hasDerivAt_id t).sub_const c).log hne).neg
        simp only [if_neg h, if_pos h1]
        convert this using 1
        · funext u; simp
        · simp [neg_div]

private lemma tendsto_arg (a : ℝ) (ha : a ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => arg ((a : ℂ) + (ε : ℂ) * I)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if a < 0 then Real.pi else 0)) := by
  have hcont : Filter.Tendsto (fun ε : ℝ => (a : ℂ) + (ε : ℂ) * I) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (a : ℂ) {w : ℂ | 0 ≤ w.im}) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have : Filter.Tendsto (fun ε : ℝ => (a : ℂ) + (ε : ℂ) * I) (nhds 0)
          (nhds ((a : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
        (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_setOf_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, sub_zero, zero_add]
      have : (0 : ℝ) < ε := hε
      linarith
  split_ifs with h
  · have := continuousWithinAt_arg_of_re_neg_of_im_zero (z := (a : ℂ)) (by simpa) (by simp)
    have h' := this.tendsto
    rw [arg_ofReal_of_neg h] at h'
    exact h'.comp hcont
  · have hpos : 0 < a := lt_of_le_of_ne (not_lt.1 h) (Ne.symm ha)
    have := continuousAt_arg (x := (a : ℂ)) (by rw [mem_slitPlane_iff]; left; simpa)
    have h' := this.tendsto
    rw [arg_ofReal_of_nonneg hpos.le] at h'
    exact h'.comp (hcont.mono_right nhdsWithin_le_nhds)

private lemma sub_eq (x ε c : ℝ) :
    (x : ℂ) + (ε : ℂ) * I - (c : ℂ) = ((x - c : ℝ) : ℂ) + (ε : ℂ) * I := by
  push_cast; ring

private lemma im_integrand (z : ℂ) (c t : ℝ) :
    ((Complex.log (z - (c : ℂ)) - Complex.log (z - (t : ℂ))) / ((t : ℂ) - (c : ℂ))).im =
      (arg (z - (c : ℂ)) - arg (z - (t : ℂ))) / (t - c) := by
  rw [show (t : ℂ) - (c : ℂ) = ((t - c : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, sub_im,
    log_im, log_im]

private lemma norm_ge_d (x ε c t s : ℝ) (hts : |t - c| < |x - c| / 2) (hs : s ∈ Set.uIcc c t) :
    |x - c| / 2 ≤ ‖(x : ℂ) + (ε : ℂ) * I - (s : ℂ)‖ := by
  have h1 : |x - s| ≤ ‖(x : ℂ) + (ε : ℂ) * I - (s : ℂ)‖ := by
    have := abs_re_le_norm ((x : ℂ) + (ε : ℂ) * I - (s : ℂ))
    simpa using this
  have h2 : |s - c| ≤ |t - c| := Set.abs_sub_left_of_mem_uIcc hs
  have h3 : |x - c| ≤ |x - s| + |s - c| := abs_sub_le x s c
  linarith

private lemma arg_bound (x c ε t : ℝ) (hxc : x ≠ c) (hε : 0 < ε) :
    |(arg ((x : ℂ) + (ε : ℂ) * I - (c : ℂ)) - arg ((x : ℂ) + (ε : ℂ) * I - (t : ℂ))) / (t - c)|
      ≤ 2 * Real.pi / |x - c| := by
  have hd : 0 < |x - c| := abs_pos.2 (sub_ne_zero.2 hxc)
  by_cases htc : t = c
  · subst htc; simp only [sub_self, div_zero, abs_zero]; positivity
  have htc' : 0 < |t - c| := abs_pos.2 (sub_ne_zero.2 htc)
  rw [abs_div, div_le_iff₀ htc']
  set z : ℂ := (x : ℂ) + (ε : ℂ) * I
  have hzim : ∀ s : ℝ, 0 ≤ (z - (s : ℂ)).im := by
    intro s; simp [z, hε.le]
  rcases le_or_gt (|x - c| / 2) |t - c| with h | h
  · have a1 := arg_nonneg_iff.2 (hzim c)
    have a2 := arg_nonneg_iff.2 (hzim t)
    have a3 := arg_le_pi (z - (c : ℂ))
    have a4 := arg_le_pi (z - (t : ℂ))
    have hA : |arg (z - (c : ℂ)) - arg (z - (t : ℂ))| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith
    have : Real.pi ≤ 2 * Real.pi / |x - c| * |t - c| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith [Real.pi_pos]
    linarith
  · have hL := CStep2.norm_log_sub_log_le (z := z) (p := c) (q := t) (δ := |x - c| / 2)
      (by simp [z, hε]) (by positivity) (fun s hs => norm_ge_d x ε c t s h hs)
    have hA : |arg (z - (c : ℂ)) - arg (z - (t : ℂ))| ≤
        ‖Complex.log (z - (c : ℂ)) - Complex.log (z - (t : ℂ))‖ := by
      have := abs_im_le_norm (Complex.log (z - (c : ℂ)) - Complex.log (z - (t : ℂ)))
      simpa [log_im] using this
    rw [abs_sub_comm c t] at hL
    have hpi := Real.pi_gt_three
    have e1 : |t - c| / (|x - c| / 2) = 2 / |x - c| * |t - c| := by field_simp
    have e2 : 2 / |x - c| ≤ 2 * Real.pi / |x - c| := by
      apply div_le_div_of_nonneg_right _ hd.le; linarith
    have e3 : 2 / |x - c| * |t - c| ≤ 2 * Real.pi / |x - c| * |t - c| :=
      mul_le_mul_of_nonneg_right e2 htc'.le
    linarith

private lemma integrand_meas_c (z : ℂ) (c : ℝ) :
    Measurable (fun t : ℝ =>
      (Complex.log (z - (c : ℂ)) - Complex.log (z - (t : ℂ))) / ((t : ℂ) - (c : ℂ))) := by
  apply Measurable.div _ (measurable_ofReal.sub_const _)
  exact measurable_const.sub (measurable_log.comp (measurable_const.sub measurable_ofReal))

private lemma integrand_bound_c (z : ℂ) (hz : 0 < z.im) (c t : ℝ) :
    ‖(Complex.log (z - (c : ℂ)) - Complex.log (z - (t : ℂ))) / ((t : ℂ) - (c : ℂ))‖ ≤ 1 / z.im := by
  by_cases htc : t = c
  · subst htc; simp only [sub_self, div_zero, norm_zero]; positivity
  have hL := CStep2.norm_log_sub_log_le (z := z) (p := c) (q := t) (δ := z.im) hz hz
    (fun s _ => by
      have := abs_im_le_norm (z - (s : ℂ))
      simp only [sub_im, ofReal_im, sub_zero] at this
      exact (le_abs_self _).trans this)
  have htc' : 0 < |t - c| := abs_pos.2 (sub_ne_zero.2 htc)
  rw [norm_div, show (t : ℂ) - (c : ℂ) = ((t - c : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_eq_abs, div_le_iff₀ htc']
  rw [abs_sub_comm c t] at hL
  calc _ ≤ |t - c| / z.im := hL
    _ = 1 / z.im * |t - c| := by ring

theorem tendsto_im_primW (x c p : ℝ) (hxc : x ≠ c) :
    Filter.Tendsto (fun ε : ℝ => (primW ((x : ℂ) + (ε : ℂ) * I) c p).im)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * limW x c p)) := by
  set F : ℝ → ℝ → ℝ := fun ε t =>
    (arg ((x : ℂ) + (ε : ℂ) * I - (c : ℂ)) - arg ((x : ℂ) + (ε : ℂ) * I - (t : ℂ))) / (t - c)
    with hF
  have heq : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∫ t in (0 : ℝ)..p, F ε t = (primW ((x : ℂ) + (ε : ℂ) * I) c p).im := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hz : 0 < ((x : ℂ) + (ε : ℂ) * I).im := by simpa using hε
    have hii := intervalIntegrable_of_bound
      (integrand_meas_c ((x : ℂ) + (ε : ℂ) * I) c).aestronglyMeasurable _
      (integrand_bound_c _ hz c) 0 p
    have him := intervalIntegral.intervalIntegral_im hii
    simp only [RCLike.im_to_complex] at him
    rw [primW, ← him]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hF]
    rw [im_integrand]
  rw [← integral_indicator_div x c p hxc, ← intervalIntegral.integral_const_mul]
  refine Filter.Tendsto.congr' heq ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * Real.pi / |x - c|) ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun ε => ?_
    apply Measurable.aestronglyMeasurable
    simp only [hF]
    apply Measurable.div _ (measurable_id.sub_const c)
    refine measurable_const.sub (measurable_arg.comp ?_)
    exact measurable_const.sub measurable_ofReal
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun t _ => ?_
    rw [Real.norm_eq_abs]
    exact arg_bound x c ε t hxc hε
  · have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({x, c} : Set ℝ) :=
      (Set.toFinite _).countable.ae_notMem _
    filter_upwards [hae] with t ht _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    have h1 := tendsto_arg (x - c) (sub_ne_zero.2 hxc)
    have h2 := tendsto_arg (x - t) (sub_ne_zero.2 (Ne.symm ht.1))
    have := (h1.sub h2).div_const (t - c)
    simp only [hF, sub_eq]
    convert this using 2
    simp only [sub_neg]
    split_ifs <;> ring

end Prim2

end

end QueueByStack.Analysis
