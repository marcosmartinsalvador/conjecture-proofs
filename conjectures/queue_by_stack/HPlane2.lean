import conjectures.queue_by_stack.HPlane1

/-!
# Analytic functions in the upper half-plane, part 2: the Littlewood–Paley identity on a
rectangle

For `ψ` analytic in the upper half-plane and `ε > 0`,
`∫_{-R}^{R} |ψ(x+iε)|² dx = 4 ∫_{-R}^{R} ∫_ε^R (y-ε) |ψ'(x+iy)|² dy dx + E`,
where `E` collects integrals over the top and the two vertical sides of the rectangle
`[-R, R] × [ε, R]`. With the decay of `Decays`, `|E| ≤ 14 C² / R`.

Proof: the Cauchy–Green formula on the rectangle for `f(z) = (Im z - ε) · conj (ψ z) · ψ' z`
(`Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable`). One has
`i ∂ₓf - ∂_y f = 2i (y-ε)|ψ'|² - conj ψ · ψ'` and `-Im (conj ψ · ψ') = ½ ∂_y |ψ|²`.
Taking imaginary parts, and using that `f = 0` on the bottom side:
`E = ∫_{-R}^{R} |ψ(x+iR)|² dx + 2 Im ∫_{-R}^{R} f(x+iR) dx
     - 2 Re ∫_ε^R (f(R+iy) - f(-R+iy)) dy`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

namespace HPlane2

/-- The open upper half-plane. -/
private theorem U_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

/-- The auxiliary function `f z = (Im z - ε) · conj (ψ z) · ψ' z`. -/
private def F (ψ : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  ((z.im - ε : ℝ) : ℂ) * (starRingEnd ℂ (ψ z)) * deriv ψ z

/-- `G = i ∂ₓ f - ∂_y f = 2i (Im z - ε) |ψ'|² - conj ψ · ψ'`. -/
private def G (ψ : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  ((2 * (z.im - ε) * ‖deriv ψ z‖ ^ 2 : ℝ) : ℂ) * I - starRingEnd ℂ (ψ z) * deriv ψ z

/-- `f` is real-differentiable in the upper half-plane, and `I • f' 1 - f' I = G`. -/
private theorem F_deriv {ψ : ℂ → ℂ} {ε : ℝ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im})
    {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (F ψ ε) (fderiv ℝ (F ψ ε) z) z ∧
      I • fderiv ℝ (F ψ ε) z 1 - fderiv ℝ (F ψ ε) z I = G ψ ε z := by
  have hU : {z : ℂ | 0 < z.im} ∈ nhds z := U_open.mem_nhds hz
  have h0 : HasDerivAt ψ (deriv ψ z) z := (hψ.differentiableAt hU).hasDerivAt
  have h1 : HasDerivAt (deriv ψ) (deriv (deriv ψ) z) z :=
    ((hψ.deriv U_open).differentiableAt hU).hasDerivAt
  have hA : HasFDerivAt (fun z : ℂ => ((z.im - ε : ℝ) : ℂ))
      (Complex.ofRealCLM.comp Complex.imCLM) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (Complex.imCLM.hasFDerivAt.sub_const ε)
  have hB := (h0.hasFDerivAt.restrictScalars ℝ).star
  have hC := h1.hasFDerivAt.restrictScalars ℝ
  have hF := (hA.mul hB).mul hC
  have hL : HasFDerivAt (F ψ ε) _ z := hF
  refine ⟨hL.differentiableAt.hasFDerivAt, ?_⟩
  rw [hL.fderiv]
  simp [G]
  rw [← Complex.conj_mul']
  ring

private theorem line_mem {x y ε : ℝ} (hε : 0 < ε) (hy : ε ≤ y) :
    (x : ℂ) + (y : ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
  show 0 < ((x : ℂ) + (y : ℂ) * I).im
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
    mul_zero, add_zero, zero_add]
  linarith

private theorem cont_y {E : Type*} [TopologicalSpace E] {h : ℂ → E} (hh : ContinuousOn h {z : ℂ | 0 < z.im}) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : ContinuousOn (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I)) (Set.Ici ε) :=
  hh.comp (by fun_prop) (fun y hy => line_mem hε hy)

private theorem cont_x {E : Type*} [TopologicalSpace E] {h : ℂ → E} (hh : ContinuousOn h {z : ℂ | 0 < z.im}) {c : ℝ} (hc : 0 < c) :
    Continuous (fun x : ℝ => h ((x : ℂ) + (c : ℂ) * I)) :=
  hh.comp_continuous (by fun_prop) (fun x => line_mem hc le_rfl)

/-- Continuity of `x ↦ ∫_ε^R h(x + iy) dy` (clamp `y` at `ε` to use a global statement). -/
private theorem param_cont {h : ℂ → ℂ} (hh : ContinuousOn h {z : ℂ | 0 < z.im}) {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    Continuous (fun x : ℝ => ∫ y in ε..R, h ((x : ℂ) + (y : ℂ) * I)) := by
  have hc : Continuous (fun p : ℝ × ℝ => h ((p.1 : ℂ) + ((max ε p.2 : ℝ) : ℂ) * I)) :=
    hh.comp_continuous (by fun_prop) (fun p => line_mem hε (le_max_left _ _))
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : ℝ) (y : ℝ) => h ((x : ℂ) + ((max ε y : ℝ) : ℂ) * I))
    (μ := MeasureTheory.volume) hc ε R
  refine this.congr (fun x => intervalIntegral.integral_congr (fun y hy => ?_))
  rw [Set.uIcc_of_le hεR] at hy
  simp only [max_eq_right hy.1]

/-- For fixed `x`: `Im ∫_ε^R G = 2 ∫_ε^R (y-ε)|ψ'|² + (|ψ(x+iR)|² - |ψ(x+iε)|²)/2`
(fundamental theorem of calculus for `y ↦ |ψ(x+iy)|²`). -/
private theorem inner_im {ψ : ℂ → ℂ} {ε R : ℝ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im})
    (hε : 0 < ε) (hεR : ε ≤ R) (x : ℝ) :
    (∫ y in ε..R, G ψ ε ((x : ℂ) + (y : ℂ) * I)).im =
      2 * (∫ y in ε..R, (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) +
      (‖ψ ((x : ℂ) + (R : ℂ) * I)‖ ^ 2 - ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) / 2 := by
  have hc0 : ContinuousOn ψ {z : ℂ | 0 < z.im} := hψ.continuousOn
  have hc1 : ContinuousOn (deriv ψ) {z : ℂ | 0 < z.im} := (hψ.deriv U_open).continuousOn
  have hsub : Set.uIcc ε R ⊆ Set.Ici ε := by
    rw [Set.uIcc_of_le hεR]; exact Set.Icc_subset_Ici_self
  have hGc : ContinuousOn (G ψ ε) {z : ℂ | 0 < z.im} := by
    unfold G
    have : ContinuousOn (fun z : ℂ => z.im) {z : ℂ | 0 < z.im} := by fun_prop
    fun_prop
  have hPc : ContinuousOn (fun z => starRingEnd ℂ (ψ z) * deriv ψ z) {z : ℂ | 0 < z.im} := by
    fun_prop
  have hint : IntervalIntegrable (fun y : ℝ => G ψ ε ((x : ℂ) + (y : ℂ) * I))
      MeasureTheory.volume ε R := ((cont_y hGc hε x).mono hsub).intervalIntegrable
  have h1 := Complex.imCLM.intervalIntegral_comp_comm hint
  simp only [Complex.imCLM_apply] at h1
  rw [← h1]
  have hpt : ∀ y : ℝ, (G ψ ε ((x : ℂ) + (y : ℂ) * I)).im =
      2 * ((y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) -
        (starRingEnd ℂ (ψ ((x : ℂ) + (y : ℂ) * I)) * deriv ψ ((x : ℂ) + (y : ℂ) * I)).im := by
    intro y
    simp only [G, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, Complex.add_im, zero_add]
    ring
  simp only [hpt]
  have hA : IntervalIntegrable (fun y : ℝ => (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2)
      MeasureTheory.volume ε R := by
    apply ContinuousOn.intervalIntegrable
    have := (cont_y hc1 hε x).mono hsub
    exact (continuousOn_id.sub continuousOn_const).mul (this.norm.pow 2)
  have hB : IntervalIntegrable (fun y : ℝ => (starRingEnd ℂ (ψ ((x : ℂ) + (y : ℂ) * I)) *
      deriv ψ ((x : ℂ) + (y : ℂ) * I)).im) MeasureTheory.volume ε R := by
    apply ContinuousOn.intervalIntegrable
    have := (cont_y hPc hε x).mono hsub
    exact Complex.continuous_im.comp_continuousOn this
  rw [intervalIntegral.integral_sub (hA.const_mul 2) hB, intervalIntegral.integral_const_mul]
  -- fundamental theorem of calculus
  have hftc : ∫ y in ε..R, (starRingEnd ℂ (ψ ((x : ℂ) + (y : ℂ) * I)) *
      deriv ψ ((x : ℂ) + (y : ℂ) * I)).im =
      (-‖ψ ((x : ℂ) + (R : ℂ) * I)‖ ^ 2 / 2) - (-‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -‖ψ ((x : ℂ) + (t : ℂ) * I)‖ ^ 2 / 2) (fun y hy => ?_) hB
    have hy' : ε ≤ y := hsub hy
    have hU := U_open.mem_nhds (line_mem (x := x) hε hy')
    have h0 : HasDerivAt ψ (deriv ψ ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (hψ.differentiableAt hU).hasDerivAt
    have hl : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (x : ℂ)
    have h3 : HasDerivAt (fun t : ℝ => ψ ((x : ℂ) + (t : ℂ) * I))
        (deriv ψ ((x : ℂ) + (y : ℂ) * I) * I) y :=
      HasDerivAt.comp (𝕜 := ℝ) (𝕜' := ℂ) (h₂ := ψ) (h := fun t : ℝ => (x : ℂ) + (t : ℂ) * I)
        y h0 hl
    have h5 := (h3.norm_sq.neg).div_const 2
    convert h5 using 1
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hftc]
  ring

private theorem decay_R {ψ : ℂ → ℂ} {C R₀ R : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ →
      ‖ψ z‖ ≤ C / ‖z‖ ∧ ‖deriv ψ z‖ ≤ C / ‖z‖ ^ 2)
    (hR0 : R₀ ≤ R) (hR : 0 < R) {z : ℂ} (hz : 0 < z.im) (hzR : R ≤ ‖z‖) :
    ‖ψ z‖ ≤ C / R ∧ ‖deriv ψ z‖ ≤ C / R ^ 2 := by
  obtain ⟨h1, h2⟩ := hdecay z hz (hR0.trans hzR)
  exact ⟨h1.trans (div_le_div_of_nonneg_left hC hR hzR),
    h2.trans (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hR.le hzR 2))⟩

/-- On the top and vertical sides, `|f| ≤ C²/R²`. -/
private theorem F_bound {ψ : ℂ → ℂ} {ε C R₀ R : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ →
      ‖ψ z‖ ≤ C / ‖z‖ ∧ ‖deriv ψ z‖ ≤ C / ‖z‖ ^ 2)
    (hR0 : R₀ ≤ R) (hR : 0 < R) {z : ℂ} (hz : 0 < z.im) (hzR : R ≤ ‖z‖)
    (him : |z.im - ε| ≤ R) : ‖F ψ ε z‖ ≤ C ^ 2 / R ^ 2 := by
  obtain ⟨h1, h2⟩ := decay_R hC hdecay hR0 hR hz hzR
  have e : ‖F ψ ε z‖ = |z.im - ε| * ‖ψ z‖ * ‖deriv ψ z‖ := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
  rw [e]
  calc |z.im - ε| * ‖ψ z‖ * ‖deriv ψ z‖ ≤ R * (C / R) * (C / R ^ 2) := by
        gcongr
    _ = C ^ 2 / R ^ 2 := by field_simp

private theorem psi_sq_bound {ψ : ℂ → ℂ} {C R₀ R : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ →
      ‖ψ z‖ ≤ C / ‖z‖ ∧ ‖deriv ψ z‖ ≤ C / ‖z‖ ^ 2)
    (hR0 : R₀ ≤ R) (hR : 0 < R) {z : ℂ} (hz : 0 < z.im) (hzR : R ≤ ‖z‖) :
    ‖‖ψ z‖ ^ 2‖ ≤ C ^ 2 / R ^ 2 := by
  obtain ⟨h1, -⟩ := decay_R hC hdecay hR0 hR hz hzR
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2


/-- The Cauchy–Green formula on `[-R, R] × [ε, R]` for `f`; the bottom side gives `0`. -/
private theorem rect_id {ψ : ℂ → ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im}) (hRε : ε ≤ R) :
    -(∫ x : ℝ in (-R)..R, F ψ ε ((x : ℂ) + (R : ℂ) * I)) +
      I • (∫ y : ℝ in ε..R, F ψ ε ((R : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in ε..R, F ψ ε (((-R : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ x : ℝ in (-R)..R, ∫ y : ℝ in ε..R, G ψ ε ((x : ℂ) + (y : ℂ) * I) := by
  have hR : 0 < R := lt_of_lt_of_le hε hRε
  have hc0 : ContinuousOn ψ {z : ℂ | 0 < z.im} := hψ.continuousOn
  have hc1 : ContinuousOn (deriv ψ) {z : ℂ | 0 < z.im} := (hψ.deriv U_open).continuousOn
  have him : ContinuousOn (fun z : ℂ => z.im) {z : ℂ | 0 < z.im} := by fun_prop
  have hFc : ContinuousOn (F ψ ε) {z : ℂ | 0 < z.im} := by
    unfold F; fun_prop
  have hGc : ContinuousOn (G ψ ε) {z : ℂ | 0 < z.im} := by
    unfold G; fun_prop
  have hsubU : Set.uIcc (-R) R ×ℂ Set.uIcc ε R ⊆ {z : ℂ | 0 < z.im} := by
    intro z hz
    have h := (Complex.mem_reProdIm.1 hz).2
    rw [Set.uIcc_of_le hRε] at h
    exact lt_of_lt_of_le hε h.1
  have hK : IsCompact (Set.uIcc (-R) R ×ℂ Set.uIcc ε R) :=
    isCompact_uIcc.reProdIm isCompact_uIcc
  have Hc : ContinuousOn (F ψ ε) (Set.uIcc (-R) R ×ℂ Set.uIcc ε R) := hFc.mono hsubU
  have Hd : ∀ z ∈ Set.Ioo (min (-R) R) (max (-R) R) ×ℂ Set.Ioo (min ε R) (max ε R) \ ∅,
      HasFDerivAt (F ψ ε) (fderiv ℝ (F ψ ε) z) z := by
    intro z hz
    have h := (Complex.mem_reProdIm.1 hz.1).2
    exact (F_deriv hψ (lt_trans (lt_min hε hR) h.1)).1
  have Hi : MeasureTheory.IntegrableOn
      (fun z => I • fderiv ℝ (F ψ ε) z 1 - fderiv ℝ (F ψ ε) z I)
      (Set.uIcc (-R) R ×ℂ Set.uIcc ε R) :=
    ((hGc.mono hsubU).integrableOn_compact hK).congr_fun
      (fun z hz => (F_deriv hψ (hsubU hz)).2.symm) hK.measurableSet
  have hrect : (∫ x : ℝ in (-R)..R, F ψ ε ((x : ℂ) + (ε : ℂ) * I)) -
      (∫ x : ℝ in (-R)..R, F ψ ε ((x : ℂ) + (R : ℂ) * I)) +
      I • (∫ y : ℝ in ε..R, F ψ ε ((R : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in ε..R, F ψ ε (((-R : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ x : ℝ in (-R)..R, ∫ y : ℝ in ε..R,
        I • fderiv ℝ (F ψ ε) ((x : ℂ) + (y : ℂ) * I) 1 -
          fderiv ℝ (F ψ ε) ((x : ℂ) + (y : ℂ) * I) I :=
    Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable (F ψ ε)
      (fun z => fderiv ℝ (F ψ ε) z) ⟨-R, ε⟩ ⟨R, R⟩ ∅ Set.countable_empty Hc Hd Hi
  have hbot : ∀ x : ℝ, F ψ ε ((x : ℂ) + (ε : ℂ) * I) = 0 := by
    intro x; simp [F]
  have hRHS : (∫ x : ℝ in (-R)..R, ∫ y : ℝ in ε..R,
        I • fderiv ℝ (F ψ ε) ((x : ℂ) + (y : ℂ) * I) 1 -
          fderiv ℝ (F ψ ε) ((x : ℂ) + (y : ℂ) * I) I) =
      ∫ x : ℝ in (-R)..R, ∫ y : ℝ in ε..R, G ψ ε ((x : ℂ) + (y : ℂ) * I) := by
    refine intervalIntegral.integral_congr (fun x _ => intervalIntegral.integral_congr
      (fun y hy => ?_))
    rw [Set.uIcc_of_le hRε] at hy
    exact (F_deriv hψ (line_mem (x := x) hε hy.1)).2
  simpa only [hbot, intervalIntegral.integral_zero, zero_sub, hRHS] using hrect

/-- Imaginary part of the area term. -/
private theorem im_id {ψ : ℂ → ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im}) (hRε : ε ≤ R) :
    (∫ x : ℝ in (-R)..R, ∫ y : ℝ in ε..R, G ψ ε ((x : ℂ) + (y : ℂ) * I)).im =
      2 * (∫ x in (-R)..R, ∫ y in ε..R, (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) +
      ((∫ x in (-R)..R, ‖ψ ((x : ℂ) + (R : ℂ) * I)‖ ^ 2) -
        ∫ x in (-R)..R, ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) / 2 := by
  have hR : 0 < R := lt_of_lt_of_le hε hRε
  have hc0 : ContinuousOn ψ {z : ℂ | 0 < z.im} := hψ.continuousOn
  have hc1 : ContinuousOn (deriv ψ) {z : ℂ | 0 < z.im} := (hψ.deriv U_open).continuousOn
  have him : ContinuousOn (fun z : ℂ => z.im) {z : ℂ | 0 < z.im} := by fun_prop
  have hGc : ContinuousOn (G ψ ε) {z : ℂ | 0 < z.im} := by
    unfold G; fun_prop
  have hHc := param_cont hGc hε hRε
  have h1 := Complex.imCLM.intervalIntegral_comp_comm
    (hHc.intervalIntegrable (μ := MeasureTheory.volume) (-R) R)
  simp only [Complex.imCLM_apply, inner_im hψ hε hRε] at h1
  rw [← h1]
  have htop : Continuous (fun x : ℝ => ‖ψ ((x : ℂ) + (R : ℂ) * I)‖ ^ 2) :=
    (cont_x hc0 hR).norm.pow 2
  have hbotc : Continuous (fun x : ℝ => ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) :=
    (cont_x hc0 hε).norm.pow 2
  have ha : (fun x : ℝ => ∫ y in ε..R, (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) =
      fun x : ℝ => ((∫ y in ε..R, G ψ ε ((x : ℂ) + (y : ℂ) * I)).im -
        (‖ψ ((x : ℂ) + (R : ℂ) * I)‖ ^ 2 - ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) / 2) / 2 := by
    funext x; rw [inner_im hψ hε hRε]; ring
  have hac : Continuous (fun x : ℝ =>
      ∫ y in ε..R, (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) := by
    rw [ha]
    exact ((Complex.continuous_im.comp hHc).sub ((htop.sub hbotc).div_const 2)).div_const 2
  have hd : Continuous (fun x : ℝ =>
      (‖ψ ((x : ℂ) + (R : ℂ) * I)‖ ^ 2 - ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) / 2) :=
    (htop.sub hbotc).div_const 2
  rw [intervalIntegral.integral_add ((hac.intervalIntegrable _ _).const_mul 2)
      (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (htop.intervalIntegrable _ _) (hbotc.intervalIntegrable _ _)]

theorem lp_trunc {ψ : ℂ → ℂ} {ε C R₀ R : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im})
    (hdecay : ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ →
      ‖ψ z‖ ≤ C / ‖z‖ ∧ ‖deriv ψ z‖ ≤ C / ‖z‖ ^ 2)
    (hR0 : R₀ ≤ R) (hRε : ε ≤ R) (hR1 : 1 ≤ R) :
    |(∫ x in (-R)..R, ‖ψ ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) -
        4 * ∫ x in (-R)..R, ∫ y in ε..R, (y - ε) * ‖deriv ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2| ≤
      14 * C ^ 2 / R := by
  have hR : 0 < R := by linarith
  have h1 := congrArg Complex.im (rect_id hε hψ hRε)
  rw [im_id hε hψ hRε] at h1
  simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h1
  set T := ∫ x : ℝ in (-R)..R, F ψ ε ((x : ℂ) + (R : ℂ) * I) with hT
  set VR := ∫ y : ℝ in ε..R, F ψ ε ((R : ℂ) + (y : ℂ) * I) with hVR
  set VL := ∫ y : ℝ in ε..R, F ψ ε (((-R : ℝ) : ℂ) + (y : ℂ) * I) with hVL
  set K := C ^ 2 / R ^ 2 with hKdef
  have bT : ‖T‖ ≤ K * |R - -R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => ?_)
    refine F_bound hC hdecay hR0 hR (by simpa using hR) ?_ ?_
    · have := Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * I)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at this
      rwa [abs_of_pos hR] at this
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      rw [abs_le]; constructor <;> linarith
  have bTop : ‖∫ x in (-R)..R, ‖ψ ((x : ℂ) + (R : ℂ) * I)‖ ^ 2‖ ≤ K * |R - -R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => ?_)
    refine psi_sq_bound hC hdecay hR0 hR (by simpa using hR) ?_
    have := Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at this
    rwa [abs_of_pos hR] at this
  have bV : ∀ c : ℝ, |c| = R →
      ‖∫ y : ℝ in ε..R, F ψ ε ((c : ℂ) + (y : ℂ) * I)‖ ≤ K * |R - ε| := by
    intro c hc
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => ?_)
    rw [Set.uIoc_of_le hRε] at hy
    have hyim : ((c : ℂ) + (y : ℂ) * I).im = y := by simp
    have hyre : ((c : ℂ) + (y : ℂ) * I).re = c := by simp
    refine F_bound hC hdecay hR0 hR (by rw [hyim]; linarith [hy.1]) ?_ ?_
    · have := Complex.abs_re_le_norm ((c : ℂ) + (y : ℂ) * I)
      rwa [hyre, hc] at this
    · rw [hyim, abs_le]; constructor <;> linarith [hy.1, hy.2]
  have bVR := bV R (abs_of_pos hR)
  have bVL := bV (-R) (by rw [abs_neg, abs_of_pos hR])
  have hTim := (abs_le.1 ((Complex.abs_im_le_norm T).trans bT))
  have hVRre := (abs_le.1 ((Complex.abs_re_le_norm VR).trans bVR))
  have hVLre := (abs_le.1 ((Complex.abs_re_le_norm VL).trans bVL))
  have hTop := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans bTop))
  have e1 : K * |R - -R| = 2 * (C ^ 2 / R) := by
    rw [hKdef, show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
    field_simp
  have e2 : K * |R - ε| ≤ C ^ 2 / R := by
    rw [abs_of_nonneg (by linarith)]
    calc K * (R - ε) ≤ K * R := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C ^ 2 / R := by rw [hKdef]; field_simp
  have e3 : 0 ≤ C ^ 2 / R := by positivity
  obtain ⟨t1, t2⟩ := hTim
  obtain ⟨r1, r2⟩ := hVRre
  obtain ⟨l1, l2⟩ := hVLre
  obtain ⟨p1, p2⟩ := hTop
  have e4 : 14 * C ^ 2 / R = 14 * (C ^ 2 / R) := by ring
  rw [abs_le, e4]
  constructor
  · linarith
  · linarith

end HPlane2

end

end QueueByStack.Analysis
