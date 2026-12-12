import conjectures.queue_by_stack.HPlane2

/-!
# Analytic functions in the upper half-plane, part 3: comparing two `L²` norms on a line

`lp_tendsto`: for a decaying `ψ`, `∫ |ψ(x+iε)|² dx` is the limit as `R → ∞` of
`4 ∫_{-R}^{R} ∫_ε^R (y-ε)|ψ'(x+iy)|² dy dx`.

`lp_compare`: if `|ψ'|² ≤ ½ (|φ₁'|² + 2 |φ₂'|² + |φ₃'|²)` pointwise in the upper half-plane,
then the same inequality holds for the integrals of `|ψ|²`, `|φᵢ|²` over every line
`Im z = ε > 0`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

namespace HPlane3

private theorem isOpen_upper : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem integrable_line_sq {ψ : ℂ → ℂ} (hψ : Decays ψ) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (fun x : ℝ => ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) := by
  have h := (HPlane1.integral_line_eq_zero hε (hψ.1.mul hψ.1)
    (HPlane1.decays_mul_bound hψ hψ)).1.norm
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, norm_mul, sq]

theorem lp_tendsto {ψ : ℂ → ℂ} (hψ : Decays ψ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun R : ℝ => 4 * ∫ x in (-R)..R, ∫ y in ε..R,
        (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2)
      Filter.atTop (nhds (∫ x : ℝ, ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2)) := by
  have hG := MeasureTheory.intervalIntegral_tendsto_integral (integrable_line_sq hψ hε)
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  obtain ⟨hd, C, R₀, hC, hR₀, hb⟩ := hψ
  have hdiff : Filter.Tendsto (fun R : ℝ =>
      (4 * ∫ x in (-R)..R, ∫ y in ε..R, (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) -
        ∫ x in (-R)..R, ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) Filter.atTop (nhds 0) := by
    have hK : Filter.Tendsto (fun R : ℝ => 14 * C ^ 2 / R) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [Filter.eventually_ge_atTop (max R₀ (max ε 1))] with R hR
    have h := HPlane2.lp_trunc hε hC hd hb ((le_max_left _ _).trans hR)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact h
  have := hG.add hdiff
  rw [add_zero] at this
  refine this.congr fun R => ?_
  simp only [id_eq]
  ring

/-- The integrand `(y - ε) ‖φ'(x + i max(y, ε))‖²`, continuous in `(x, y)`. -/
private def gfun (ε : ℝ) (φ : ℂ → ℂ) (x y : ℝ) : ℝ :=
  (y - ε) * ‖deriv φ ((x : ℂ) + ((max y ε : ℝ) : ℂ) * I)‖ ^ 2

private theorem gfun_im (ε x y : ℝ) (hε : 0 < ε) :
    0 < ((x : ℂ) + ((max y ε : ℝ) : ℂ) * I).im := by
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add]
  exact lt_of_lt_of_le hε (le_max_right _ _)

private theorem cont_g {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z : ℂ | 0 < z.im}) {ε : ℝ}
    (hε : 0 < ε) : Continuous (Function.uncurry (gfun ε φ)) := by
  have hc : ContinuousOn (deriv φ) {z : ℂ | 0 < z.im} :=
    (hφ.deriv isOpen_upper).continuousOn
  have h2 : Continuous (fun p : ℝ × ℝ => deriv φ ((p.1 : ℂ) + ((max p.2 ε : ℝ) : ℂ) * I)) :=
    hc.comp_continuous (by fun_prop) fun p => gfun_im ε p.1 p.2 hε
  show Continuous (fun p : ℝ × ℝ =>
      (p.2 - ε) * ‖deriv φ ((p.1 : ℂ) + ((max p.2 ε : ℝ) : ℂ) * I)‖ ^ 2)
  fun_prop

private theorem dbl_eq {φ : ℂ → ℂ} {ε R : ℝ} (hR : ε ≤ R) :
    (∫ x in (-R)..R, ∫ y in ε..R, (y - ε) * ‖deriv φ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) =
      ∫ x in (-R)..R, ∫ y in ε..R, gfun ε φ x y := by
  congr 1
  funext x
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hR] at hy
  simp only [gfun, max_eq_left hy.1]

theorem lp_compare {ψ φ₁ φ₂ φ₃ : ℂ → ℂ} (hψ : Decays ψ) (h₁ : Decays φ₁) (h₂ : Decays φ₂)
    (h₃ : Decays φ₃)
    (hpt : ∀ z : ℂ, 0 < z.im → ‖deriv ψ z‖ ^ 2 ≤
      1 / 2 * (‖deriv φ₁ z‖ ^ 2 + 2 * ‖deriv φ₂ z‖ ^ 2 + ‖deriv φ₃ z‖ ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 ≤
      1 / 2 * ((∫ x : ℝ, ‖φ₁ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) +
        2 * (∫ x : ℝ, ‖φ₂ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) +
        ∫ x : ℝ, ‖φ₃ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) := by
  have hlim := (((lp_tendsto h₁ hε).add ((lp_tendsto h₂ hε).const_mul 2)).add
    (lp_tendsto h₃ hε)).const_mul (1 / 2)
  refine le_of_tendsto_of_tendsto (lp_tendsto hψ hε) hlim ?_
  filter_upwards [Filter.eventually_ge_atTop ε] with R hR
  have hRR : -R ≤ R := by linarith
  rw [dbl_eq (φ := ψ) hR, dbl_eq (φ := φ₁) hR, dbl_eq (φ := φ₂) hR, dbl_eq (φ := φ₃) hR]
  have gc : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ {z : ℂ | 0 < z.im} →
      Continuous (Function.uncurry (gfun ε φ)) := fun φ hφ => cont_g hφ hε
  have gy : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ {z : ℂ | 0 < z.im} → ∀ x : ℝ,
      Continuous (gfun ε φ x) := fun φ hφ x => (gc φ hφ).uncurry_left x
  have Ic : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ {z : ℂ | 0 < z.im} →
      Continuous (fun x => ∫ y in ε..R, gfun ε φ x y) := fun φ hφ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (gc φ hφ) ε R
  -- inner inequality
  have inner : ∀ x : ℝ, (∫ y in ε..R, gfun ε ψ x y) ≤
      1 / 2 * ((∫ y in ε..R, gfun ε φ₁ x y) + 2 * (∫ y in ε..R, gfun ε φ₂ x y) +
        ∫ y in ε..R, gfun ε φ₃ x y) := by
    intro x
    have c1 := gy φ₁ h₁.1 x
    have c2 := gy φ₂ h₂.1 x
    have c3 := gy φ₃ h₃.1 x
    have i1 : IntervalIntegrable (fun y => gfun ε φ₁ x y) MeasureTheory.volume ε R :=
      c1.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun y => 2 * gfun ε φ₂ x y) MeasureTheory.volume ε R :=
      (c2.const_mul 2).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun y => gfun ε φ₃ x y) MeasureTheory.volume ε R :=
      c3.intervalIntegrable _ _
    have e : (∫ y in ε..R, 1 / 2 * (gfun ε φ₁ x y + 2 * gfun ε φ₂ x y + gfun ε φ₃ x y)) =
        1 / 2 * ((∫ y in ε..R, gfun ε φ₁ x y) + 2 * (∫ y in ε..R, gfun ε φ₂ x y) +
          ∫ y in ε..R, gfun ε φ₃ x y) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
    rw [← e]
    refine intervalIntegral.integral_mono_on hR ((gy ψ hψ.1 x).intervalIntegrable _ _)
      ((((c1.add (c2.const_mul 2)).add c3).const_mul _).intervalIntegrable _ _) ?_
    intro y hy
    have hz := gfun_im ε x y hε
    have h0 : 0 ≤ y - ε := sub_nonneg.mpr hy.1
    have := mul_le_mul_of_nonneg_left (hpt _ hz) h0
    simp only [gfun]
    linarith
  have d1 := Ic φ₁ h₁.1
  have d2 := Ic φ₂ h₂.1
  have d3 := Ic φ₃ h₃.1
  have j1 : IntervalIntegrable (fun x => ∫ y in ε..R, gfun ε φ₁ x y) MeasureTheory.volume
      (-R) R := d1.intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun x => 2 * ∫ y in ε..R, gfun ε φ₂ x y) MeasureTheory.volume
      (-R) R := (d2.const_mul 2).intervalIntegrable _ _
  have j3 : IntervalIntegrable (fun x => ∫ y in ε..R, gfun ε φ₃ x y) MeasureTheory.volume
      (-R) R := d3.intervalIntegrable _ _
  have e : (∫ x in (-R)..R, 1 / 2 * ((∫ y in ε..R, gfun ε φ₁ x y) +
        2 * (∫ y in ε..R, gfun ε φ₂ x y) + ∫ y in ε..R, gfun ε φ₃ x y)) =
      1 / 2 * ((∫ x in (-R)..R, ∫ y in ε..R, gfun ε φ₁ x y) +
        2 * (∫ x in (-R)..R, ∫ y in ε..R, gfun ε φ₂ x y) +
        ∫ x in (-R)..R, ∫ y in ε..R, gfun ε φ₃ x y) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j1.add j2) j3,
      intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul]
  have outer := intervalIntegral.integral_mono_on hRR
    ((Ic ψ hψ.1).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (((j1.add j2).add j3).const_mul (1 / 2 : ℝ))
    (fun x _ => inner x)
  rw [e] at outer
  linarith

end HPlane3

end

end QueueByStack.Analysis
