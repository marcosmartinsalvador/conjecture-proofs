import Mathlib

/-!
# Analytic functions in the upper half-plane, part 1: Cauchy's theorem on a horizontal line

`Decays ψ` says that `ψ` is analytic in the open upper half-plane and that, far from the
origin, `|ψ| ≤ C/|z|` and `|ψ'| ≤ C/|z|²`.

`integral_line_eq_zero`: if `ψ` is analytic in the upper half-plane and `|ψ| ≤ C/|z|²` far
out, then `∫ ψ (x + iε) dx = 0` for every `ε > 0`. (Cauchy's theorem on the rectangle
`[-R, R] × [ε, R]`; the three far sides tend to `0`.)
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

/-- `ψ` is analytic in the open upper half-plane and, far from the origin, `‖ψ z‖ ≤ C / ‖z‖`
and `‖ψ' z‖ ≤ C / ‖z‖ ^ 2`. -/
def Decays (ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im} ∧
    ∃ C R₀ : ℝ, 0 ≤ C ∧ 1 ≤ R₀ ∧ ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ →
      ‖ψ z‖ ≤ C / ‖z‖ ∧ ‖deriv ψ z‖ ≤ C / ‖z‖ ^ 2

namespace HPlane1

private theorem isOpen_upper : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The product of two decaying functions decays. -/
theorem decays_mul {ψ₁ ψ₂ : ℂ → ℂ} (h₁ : Decays ψ₁) (h₂ : Decays ψ₂) :
    Decays (fun z => ψ₁ z * ψ₂ z) := by
  obtain ⟨hd₁, C₁, R₁, hC₁, hR₁, hb₁⟩ := h₁
  obtain ⟨hd₂, C₂, R₂, hC₂, hR₂, hb₂⟩ := h₂
  refine ⟨hd₁.mul hd₂, 2 * C₁ * C₂, max R₁ R₂, by positivity, le_max_of_le_left hR₁, ?_⟩
  intro z hz hzR
  have hr1 : 1 ≤ ‖z‖ := le_trans (le_max_of_le_left hR₁) hzR
  have hr0 : 0 < ‖z‖ := by linarith
  obtain ⟨a1, a1'⟩ := hb₁ z hz (le_trans (le_max_left _ _) hzR)
  obtain ⟨a2, a2'⟩ := hb₂ z hz (le_trans (le_max_right _ _) hzR)
  have c1 : C₁ / ‖z‖ ≤ C₁ := div_le_self hC₁ hr1
  have c2 : C₂ / ‖z‖ ≤ C₂ := div_le_self hC₂ hr1
  have hU : {z : ℂ | 0 < z.im} ∈ nhds z := isOpen_upper.mem_nhds hz
  have e1 : DifferentiableAt ℂ ψ₁ z := (hd₁ z hz).differentiableAt hU
  have e2 : DifferentiableAt ℂ ψ₂ z := (hd₂ z hz).differentiableAt hU
  constructor
  · rw [norm_mul]
    calc ‖ψ₁ z‖ * ‖ψ₂ z‖ ≤ (C₁ / ‖z‖) * C₂ :=
          mul_le_mul a1 (a2.trans c2) (norm_nonneg _) (by positivity)
      _ ≤ 2 * C₁ * C₂ / ‖z‖ := by
          rw [div_mul_eq_mul_div]
          gcongr
          nlinarith [mul_nonneg hC₁ hC₂]
  · have hder : HasDerivAt (fun y => ψ₁ y * ψ₂ y) (deriv ψ₁ z * ψ₂ z + ψ₁ z * deriv ψ₂ z) z :=
      e1.hasDerivAt.mul e2.hasDerivAt
    rw [hder.deriv]
    calc ‖deriv ψ₁ z * ψ₂ z + ψ₁ z * deriv ψ₂ z‖
        ≤ ‖deriv ψ₁ z‖ * ‖ψ₂ z‖ + ‖ψ₁ z‖ * ‖deriv ψ₂ z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (C₁ / ‖z‖ ^ 2) * C₂ + C₁ * (C₂ / ‖z‖ ^ 2) := by
          gcongr
          · exact a2.trans c2
          · exact a1.trans c1
      _ = 2 * C₁ * C₂ / ‖z‖ ^ 2 := by ring

/-- The product of two decaying functions is `O(1/|z|²)`. -/
theorem decays_mul_bound {ψ₁ ψ₂ : ℂ → ℂ} (h₁ : Decays ψ₁) (h₂ : Decays ψ₂) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ → ‖ψ₁ z * ψ₂ z‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨_, C₁, R₁, hC₁, hR₁, hb₁⟩ := h₁
  obtain ⟨_, C₂, R₂, hC₂, hR₂, hb₂⟩ := h₂
  refine ⟨C₁ * C₂, max R₁ R₂, by positivity, ?_⟩
  intro z hz hzR
  have hr1 : 1 ≤ ‖z‖ := le_trans (le_max_of_le_left hR₁) hzR
  have hr0 : 0 < ‖z‖ := by linarith
  obtain ⟨a1, _⟩ := hb₁ z hz (le_trans (le_max_left _ _) hzR)
  obtain ⟨a2, _⟩ := hb₂ z hz (le_trans (le_max_right _ _) hzR)
  rw [norm_mul]
  calc ‖ψ₁ z‖ * ‖ψ₂ z‖ ≤ (C₁ / ‖z‖) * (C₂ / ‖z‖) :=
        mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ / ‖z‖ ^ 2 := by ring

/-- A decaying function is continuous along every horizontal line in the upper half-plane. -/
theorem continuous_line {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im}) {ε : ℝ}
    (hε : 0 < ε) : Continuous (fun x : ℝ => ψ ((x : ℂ) + (ε : ℂ) * I)) := by
  refine hψ.continuousOn.comp_continuous (by fun_prop) ?_
  intro x
  simp [hε]

/-- A continuous function on `ℝ` that is `O(1/x²)` far out is integrable. -/
private theorem integrable_of_inv_sq {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hb : ∀ x : ℝ, R ≤ |x| → ‖f x‖ ≤ C / x ^ 2) : MeasureTheory.Integrable f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  set K : ℝ := max (|M| * (1 + R ^ 2)) (2 * C)
  refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  show ‖f x‖ ≤ K * (1 + x ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases hx : R ≤ |x|
  · have hx2 : 1 ≤ x ^ 2 := by
      have : 1 ≤ |x| := hR.trans hx
      nlinarith [sq_abs x, abs_nonneg x]
    have h1 := hb x hx
    have hx0 : 0 < x ^ 2 := by linarith
    rw [le_div_iff₀ hx0] at h1
    have : ‖f x‖ * (1 + x ^ 2) ≤ 2 * C := by nlinarith [norm_nonneg (f x)]
    exact this.trans (le_max_right _ _)
  · replace hx := not_le.mp hx
    have hmem : x ∈ Set.Icc (-R) R := ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hx.le⟩
    have h1 : ‖f x‖ ≤ |M| := (hM x hmem).trans (le_abs_self M)
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx.le 2
    have : ‖f x‖ * (1 + x ^ 2) ≤ |M| * (1 + R ^ 2) :=
      mul_le_mul h1 (by linarith) hpos.le (abs_nonneg M)
    exact this.trans (le_max_left _ _)

/-- Cauchy's theorem on a horizontal line: an analytic function in the upper half-plane
that is `O(1/|z|²)` far out has integral `0` along every line `Im z = ε > 0`. -/
theorem integral_line_eq_zero {ψ : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im})
    (hdecay : ∃ C R₀ : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ → ‖ψ z‖ ≤ C / ‖z‖ ^ 2) :
    MeasureTheory.Integrable (fun x : ℝ => ψ ((x : ℂ) + (ε : ℂ) * I)) ∧
      ∫ x : ℝ, ψ ((x : ℂ) + (ε : ℂ) * I) = 0 := by
  obtain ⟨C, R₀, hC, hb⟩ := hdecay
  set R₁ : ℝ := max R₀ 1
  -- pointwise bound: far points have `‖ψ z‖ ≤ C / R ^ 2`
  have far : ∀ (R : ℝ) (z : ℂ), R₁ ≤ R → 0 < z.im → R ≤ ‖z‖ → ‖ψ z‖ ≤ C / R ^ 2 := by
    intro R z hR hz hzR
    have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right R₀ 1).trans hR)
    refine (hb z hz ((le_max_left R₀ 1).trans (hR.trans hzR))).trans ?_
    gcongr
  have hint : MeasureTheory.Integrable (fun x : ℝ => ψ ((x : ℂ) + (ε : ℂ) * I)) := by
    refine integrable_of_inv_sq (continuous_line hψ hε) hC (le_max_right R₀ 1) ?_
    intro x hx
    have hz : |x| ≤ ‖(x : ℂ) + (ε : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + (ε : ℂ) * I)
      simpa using this
    have h := far |x| _ hx (by simpa using hε) hz
    rwa [sq_abs] at h
  refine ⟨hint, ?_⟩
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral hint
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hzero : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, ψ ((x : ℂ) + (ε : ℂ) * I))
      Filter.atTop (nhds 0) := by
    have hK : Filter.Tendsto (fun R : ℝ => 4 * C / R) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [Filter.eventually_ge_atTop (max R₁ ε)] with R hR
    have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
    have hRε : ε ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := lt_of_lt_of_le hε hRε
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn ψ
      (⟨-R, ε⟩ : ℂ) (⟨R, R⟩ : ℂ) (by
        refine hψ.mono ?_
        intro z hz
        rw [Complex.mem_reProdIm] at hz
        have h2 := hz.2
        simp only at h2
        rw [Set.uIcc_of_le hRε] at h2
        show 0 < z.im
        exact lt_of_lt_of_le hε h2.1)
    simp only at hrect
    have heq : (∫ x in (-R)..R, ψ ((x : ℂ) + (ε : ℂ) * I)) =
        (∫ x in (-R)..R, ψ ((x : ℂ) + (R : ℂ) * I)) - I • (∫ y in ε..R, ψ ((R : ℂ) + y * I)) +
          I • ∫ y in ε..R, ψ ((-R : ℝ) + y * I) := by
      linear_combination hrect
    rw [heq]
    -- bounds on the three sides
    have htop : ‖∫ x in (-R)..R, ψ ((x : ℂ) + (R : ℂ) * I)‖ ≤ C / R ^ 2 * |R - -R| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
      refine far R _ hR1 (by simpa using hR0) ?_
      have := Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * I)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add] at this
      rwa [abs_of_pos hR0] at this
    have hside : ∀ s : ℝ, |s| = R →
        ‖∫ y in ε..R, ψ ((s : ℂ) + y * I)‖ ≤ C / R ^ 2 * |R - ε| := by
      intro s hs
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      rw [Set.uIoc_of_le hRε] at hy
      refine far R _ hR1 (by simpa using hε.trans hy.1) ?_
      have := Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at this
      rwa [hs] at this
    have hr := hside R (abs_of_pos hR0)
    have hl := hside (-R) (by rw [abs_neg, abs_of_pos hR0])
    have e1 : |R - -R| = 2 * R := by rw [abs_of_pos (by linarith)]; ring
    have e2 : |R - ε| ≤ R := by rw [abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ ‖(∫ x in (-R)..R, ψ ((x : ℂ) + (R : ℂ) * I)) -
            I • ∫ y in ε..R, ψ ((R : ℂ) + y * I)‖ +
            ‖I • ∫ y in ε..R, ψ (((-R : ℝ) : ℂ) + y * I)‖ := norm_add_le _ _
      _ ≤ ‖∫ x in (-R)..R, ψ ((x : ℂ) + (R : ℂ) * I)‖ +
            ‖I • ∫ y in ε..R, ψ ((R : ℂ) + y * I)‖ +
            ‖I • ∫ y in ε..R, ψ (((-R : ℝ) : ℂ) + y * I)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ C / R ^ 2 * (2 * R) + C / R ^ 2 * R + C / R ^ 2 * R := by
          rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
          rw [e1] at htop
          have hCR : 0 ≤ C / R ^ 2 := by positivity
          gcongr
          · exact hr.trans (mul_le_mul_of_nonneg_left e2 hCR)
          · exact hl.trans (mul_le_mul_of_nonneg_left e2 hCR)
      _ = 4 * C / R := by field_simp; ring
  exact tendsto_nhds_unique hlim hzero

end HPlane1

end

end QueueByStack.Analysis
