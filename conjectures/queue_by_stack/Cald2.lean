import conjectures.queue_by_stack.Cald1
import conjectures.queue_by_stack.Prim3
import conjectures.queue_by_stack.Riesz1

/-!
# Calderón's estimate, part 2: letting the line come down to the real axis

Along the heights `ε = 1/(m+1)`:
* `Im prim e a c (x + iε) → Q(x) := stepR e c x · hilbR e a x + tfun e a c x / π` for every
  `x` that is not an edge (`Prim3.tendsto_im_prim`), and `(Im P)² ≤ |P|²`; by Fatou's lemma
  `∫ Q² ≤ liminf ∫ |P(x+iε)|² dx`;
* `∫ (|F_a(x+iε)|² + |F_c(x+iε)|²)² dx → ∫ ((s_a² + h_a²) + (s_c² + h_c²))² dx` by dominated
  convergence (`Riesz1.boundary_dominated`, `Riesz1.tendsto_boundary_seq`), where
  `s = stepR`, `h = hilbR`.
With `Cald1.prim_line_le` this gives `∫ Q² ≤ ½ ∫ ((s_a² + h_a²) + (s_c² + h_c²))²`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

namespace Cald2

private theorem sq4_le (u v w z : ℝ) : (u + v + w + z) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (u - z), sq_nonneg (v - w),
    sq_nonneg (v - z), sq_nonneg (w - z)]

private theorem pt1 (s h t k : ℝ) :
    |((s ^ 2 + h ^ 2) + (t ^ 2 + k ^ 2)) ^ 2| ≤ 4 * ((s ^ 4 + h ^ 4) + (t ^ 4 + k ^ 4)) := by
  rw [abs_of_nonneg (by positivity)]
  calc ((s ^ 2 + h ^ 2) + (t ^ 2 + k ^ 2)) ^ 2 = (s ^ 2 + h ^ 2 + t ^ 2 + k ^ 2) ^ 2 := by ring
    _ ≤ 4 * ((s ^ 2) ^ 2 + (h ^ 2) ^ 2 + (t ^ 2) ^ 2 + (k ^ 2) ^ 2) := sq4_le _ _ _ _
    _ = 4 * ((s ^ 4 + h ^ 4) + (t ^ 4 + k ^ 4)) := by ring

private theorem pt2 {u v A B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : u ≤ A) (hB : v ≤ B) :
    (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * A ^ 4 + 2 * B ^ 4 := by
  have h1 : u ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hu hA 2
  have h2 : v ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hv hB 2
  have h3 : (u ^ 2 + v ^ 2) ^ 2 ≤ (A ^ 2 + B ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [sq_nonneg (A ^ 2 - B ^ 2)]

private theorem pt3 (s h T p : ℝ) (hp : p ≠ 0) :
    |(s * h + T / p) ^ 2| ≤ (s ^ 4 + h ^ 4) + 2 / p ^ 2 * T ^ 2 := by
  rw [abs_of_nonneg (by positivity)]
  have e1 : 2 / p ^ 2 * T ^ 2 = 2 * (T / p) ^ 2 := by field_simp
  rw [e1]
  nlinarith [sq_nonneg (s * h - T / p), sq_nonneg (s ^ 2 - h ^ 2)]

private theorem norm_sq_bd (s h : ℝ) : ‖(s : ℂ) + I * (h : ℂ)‖ ^ 2 = s ^ 2 + h ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private theorem height_pos (m : ℕ) : 0 < (1 / ((m : ℝ) + 1) : ℝ) := by positivity

private theorem height_le_one (m : ℕ) : (1 / ((m : ℝ) + 1) : ℝ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private theorem tendsto_height :
    Filter.Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1) : ℝ)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun m => ?_⟩
  simp only [Set.mem_Ioi]
  positivity

theorem integrable_boundary_sq (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0) :
    MeasureTheory.Integrable (fun x : ℝ =>
      ((stepR e a x ^ 2 + hilbR e a x ^ 2) + (stepR e c x ^ 2 + hilbR e c x ^ 2)) ^ 2) := by
  have hsa := CStep1.integrable_stepR_pow e a ha 4 (by norm_num)
  have hsc := CStep1.integrable_stepR_pow e c hc 4 (by norm_num)
  have hha := Riesz1.integrable_hilbR_four e a ha
  have hhc := Riesz1.integrable_hilbR_four e c hc
  have m1 := CStep1.measurable_stepR e a
  have m2 := CStep1.measurable_stepR e c
  have m3 := CStep1.measurable_hilbR e a
  have m4 := CStep1.measurable_hilbR e c
  refine MeasureTheory.Integrable.mono' (((hsa.add hha).add (hsc.add hhc)).const_mul 4) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    exact pt1 _ _ _ _

theorem tendsto_line_integral (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0) :
    Filter.Tendsto
      (fun m : ℕ => ∫ x : ℝ,
        (‖cauchyStep e a ((x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * I)‖ ^ 2 +
          ‖cauchyStep e c ((x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * I)‖ ^ 2) ^ 2)
      Filter.atTop
      (nhds (∫ x : ℝ,
        ((stepR e a x ^ 2 + hilbR e a x ^ 2) + (stepR e c x ^ 2 + hilbR e c x ^ 2)) ^ 2)) := by
  obtain ⟨Ga, -, hGa0, -, hGa4, hGab, -⟩ := Riesz1.boundary_dominated e a ha
  obtain ⟨Gc, -, hGc0, -, hGc4, hGcb, -⟩ := Riesz1.boundary_dominated e c hc
  apply MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x => 2 * Ga x ^ 4 + 2 * Gc x ^ 4)
  · intro m
    have h1 := HPlane1.continuous_line (CStep2.decays_cauchyStep e a ha).1 (height_pos m)
    have h2 := HPlane1.continuous_line (CStep2.decays_cauchyStep e c hc).1 (height_pos m)
    exact (((h1.norm.pow 2).add (h2.norm.pow 2)).pow 2).aestronglyMeasurable
  · exact (hGa4.const_mul 2).add (hGc4.const_mul 2)
  · intro m
    filter_upwards [CStep1.ae_ne_edges e] with x hx
    have b1 := hGab _ (height_pos m) (height_le_one m) x hx
    have b2 := hGcb _ (height_pos m) (height_le_one m) x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pt2 (norm_nonneg _) (norm_nonneg _) b1 b2
  · filter_upwards [CStep1.ae_ne_edges e] with x hx
    have t1 := Riesz1.tendsto_boundary_seq e a ha hx
    have t2 := Riesz1.tendsto_boundary_seq e c hc hx
    have := ((t1.norm.pow 2).add (t2.norm.pow 2)).pow 2
    rw [norm_sq_bd, norm_sq_bd] at this
    exact this

theorem boundary_ineq (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0) :
    MeasureTheory.Integrable
        (fun x : ℝ => (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2) ∧
      ∫ x : ℝ, (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2 ≤
        1 / 2 * ∫ x : ℝ,
          ((stepR e a x ^ 2 + hilbR e a x ^ 2) + (stepR e c x ^ 2 + hilbR e c x ^ 2)) ^ 2 := by
  have hsc := CStep1.integrable_stepR_pow e c hc 4 (by norm_num)
  have hha := Riesz1.integrable_hilbR_four e a ha
  have hT := Prim3.integrable_tfun_sq e a c
  have m2 := CStep1.measurable_stepR e c
  have m3 := CStep1.measurable_hilbR e a
  have m5 := Prim3.measurable_tfun e a c
  have hQint : MeasureTheory.Integrable
      (fun x : ℝ => (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2) := by
    refine MeasureTheory.Integrable.mono' ((hsc.add hha).add (hT.const_mul (2 / Real.pi ^ 2)))
      ?_ ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]
      exact pt3 _ _ _ _ Real.pi_ne_zero
  refine ⟨hQint, ?_⟩
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal ((stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2)
      ≤ Filter.liminf (fun m : ℕ => ENNReal.ofReal
          (‖prim e a c ((x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * I)‖ ^ 2)) Filter.atTop := by
    filter_upwards [CStep1.ae_ne_edges e] with x hx
    have hlim := (Prim3.tendsto_im_prim e a c hc hx).comp tendsto_height
    have t := (ENNReal.continuous_ofReal.tendsto _).comp (hlim.pow 2)
    rw [← t.liminf_eq]
    apply Filter.liminf_le_liminf (Filter.Eventually.of_forall fun m => ?_)
    apply ENNReal.ofReal_le_ofReal
    simp only [Function.comp_apply]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hmeas : ∀ m : ℕ, Measurable (fun x : ℝ => ENNReal.ofReal
      (‖prim e a c ((x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * I)‖ ^ 2)) := fun m =>
    ((HPlane1.continuous_line (Prim1.decays_prim e a c ha hc).1 (height_pos m)).norm.pow
      2).measurable.ennreal_ofReal
  have hRlim := (ENNReal.continuous_ofReal.tendsto _).comp
    ((tendsto_line_integral e a c ha hc).const_mul (1 / 2))
  have hmain : ENNReal.ofReal
      (∫ x : ℝ, (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2) ≤
      ENNReal.ofReal (1 / 2 * ∫ x : ℝ,
          ((stepR e a x ^ 2 + hilbR e a x ^ 2) + (stepR e c x ^ 2 + hilbR e c x ^ 2)) ^ 2) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hQint
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    refine (MeasureTheory.lintegral_mono_ae hpt).trans
      ((MeasureTheory.lintegral_liminf_le hmeas).trans ?_)
    rw [← hRlim.liminf_eq]
    apply Filter.liminf_le_liminf (Filter.Eventually.of_forall fun m => ?_)
    simp only [Function.comp_apply]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (Cald1.integrable_prim_line_sq e a c ha hc (height_pos m))
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Cald1.prim_line_le e a c ha hc (height_pos m))
  have hnn : 0 ≤ 1 / 2 * ∫ x : ℝ,
      ((stepR e a x ^ 2 + hilbR e a x ^ 2) + (stepR e c x ^ 2 + hilbR e c x ^ 2)) ^ 2 :=
    mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg fun x => sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 hmain

end Cald2

end

end QueueByStack.Analysis
