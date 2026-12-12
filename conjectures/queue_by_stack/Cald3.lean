import conjectures.queue_by_stack.Cald2
import conjectures.queue_by_stack.Riesz2

/-!
# Calderón's estimate, part 3: the bound for `tfun`

With `s = stepR`, `h = hilbR`, `T = tfun e a c`, `Q = s_c h_a + T/π`, `X = ∫ s_a⁴`,
`Y = ∫ s_c⁴`:
* `∫ Q² ≤ ½ ∫ (s_a² + h_a² + s_c² + h_c²)² ≤ 2 ∫ (s_a⁴ + h_a⁴ + s_c⁴ + h_c⁴) ≤ 70 (X + Y)`
  (`Cald2.boundary_ineq`, `Riesz2.hilbR_four`);
* `(T/π)² = (Q - s_c h_a)² ≤ 2 Q² + s_c⁴ + h_a⁴`, so `∫ (T/π)² ≤ 140 (X + Y) + Y + 34 X`.
Hence `∫ T² ≤ 174 π² (X + Y)`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

namespace Cald3

private theorem bd4 (s h t k : ℝ) :
    ((s ^ 2 + h ^ 2) + (t ^ 2 + k ^ 2)) ^ 2 ≤ 4 * ((s ^ 4 + h ^ 4) + (t ^ 4 + k ^ 4)) := by
  nlinarith [sq_nonneg (s ^ 2 - h ^ 2), sq_nonneg (s ^ 2 - t ^ 2), sq_nonneg (s ^ 2 - k ^ 2),
    sq_nonneg (h ^ 2 - t ^ 2), sq_nonneg (h ^ 2 - k ^ 2), sq_nonneg (t ^ 2 - k ^ 2)]

private theorem aux_u (s h u : ℝ) : u ^ 2 ≤ 2 * (s * h + u) ^ 2 + s ^ 4 + h ^ 4 := by
  nlinarith [sq_nonneg (u + 2 * (s * h)), sq_nonneg (s ^ 2 - h ^ 2)]

private theorem bdT (s h T p : ℝ) (hp : 0 < p) :
    T ^ 2 ≤ p ^ 2 * ((2 * (s * h + T / p) ^ 2 + s ^ 4) + h ^ 4) := by
  have e1 : T ^ 2 = p ^ 2 * (T / p) ^ 2 := by field_simp
  rw [e1]
  have := aux_u s h (T / p)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem tfun_sq_integral_le (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0) :
    ∫ x : ℝ, tfun e a c x ^ 2 ≤
      174 * Real.pi ^ 2 * ((∫ x : ℝ, stepR e a x ^ 4) + ∫ x : ℝ, stepR e c x ^ 4) := by
  have hsa := CStep1.integrable_stepR_pow e a ha 4 (by norm_num)
  have hsc := CStep1.integrable_stepR_pow e c hc 4 (by norm_num)
  have hha := Riesz1.integrable_hilbR_four e a ha
  have hhc := Riesz1.integrable_hilbR_four e c hc
  have hT := Prim3.integrable_tfun_sq e a c
  obtain ⟨hQ, hQle⟩ := Cald2.boundary_ineq e a c ha hc
  have hHa := Riesz2.hilbR_four e a ha
  have hHc := Riesz2.hilbR_four e c hc
  have hX : 0 ≤ ∫ x : ℝ, stepR e a x ^ 4 :=
    MeasureTheory.integral_nonneg fun x => by positivity
  have hY : 0 ≤ ∫ x : ℝ, stepR e c x ^ 4 :=
    MeasureTheory.integral_nonneg fun x => by positivity
  have hB : ∫ x : ℝ,
      ((stepR e a x ^ 2 + hilbR e a x ^ 2) + (stepR e c x ^ 2 + hilbR e c x ^ 2)) ^ 2 ≤
      4 * (((∫ x : ℝ, stepR e a x ^ 4) + ∫ x : ℝ, hilbR e a x ^ 4) +
        ((∫ x : ℝ, stepR e c x ^ 4) + ∫ x : ℝ, hilbR e c x ^ 4)) := by
    have e1 : ∫ x : ℝ, 4 * ((stepR e a x ^ 4 + hilbR e a x ^ 4) +
        (stepR e c x ^ 4 + hilbR e c x ^ 4)) =
        4 * (((∫ x : ℝ, stepR e a x ^ 4) + ∫ x : ℝ, hilbR e a x ^ 4) +
          ((∫ x : ℝ, stepR e c x ^ 4) + ∫ x : ℝ, hilbR e c x ^ 4)) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (f := fun x => stepR e a x ^ 4 + hilbR e a x ^ 4)
          (g := fun x => stepR e c x ^ 4 + hilbR e c x ^ 4) (hsa.add hha) (hsc.add hhc),
        MeasureTheory.integral_add hsa hha, MeasureTheory.integral_add hsc hhc]
    rw [← e1]
    exact MeasureTheory.integral_mono (Cald2.integrable_boundary_sq e a c ha hc)
      (((hsa.add hha).add (hsc.add hhc)).const_mul 4) fun x => bd4 _ _ _ _
  have hT2 : ∫ x : ℝ, tfun e a c x ^ 2 ≤
      Real.pi ^ 2 * ((2 * (∫ x : ℝ, (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2)
        + ∫ x : ℝ, stepR e c x ^ 4) + ∫ x : ℝ, hilbR e a x ^ 4) := by
    have i1 : MeasureTheory.Integrable (fun x : ℝ =>
        2 * (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2) := hQ.const_mul 2
    have i2 : MeasureTheory.Integrable (fun x : ℝ =>
        2 * (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2 + stepR e c x ^ 4) :=
      i1.add hsc
    have i3 : MeasureTheory.Integrable (fun x : ℝ =>
        (2 * (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2 + stepR e c x ^ 4) +
          hilbR e a x ^ 4) := i2.add hha
    have i4 : MeasureTheory.Integrable (fun x : ℝ => Real.pi ^ 2 *
        ((2 * (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2 + stepR e c x ^ 4) +
          hilbR e a x ^ 4)) := i3.const_mul (Real.pi ^ 2)
    have e2 : ∫ x : ℝ, Real.pi ^ 2 *
        ((2 * (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2 + stepR e c x ^ 4) +
          hilbR e a x ^ 4) =
        Real.pi ^ 2 * ((2 * (∫ x : ℝ, (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2)
          + ∫ x : ℝ, stepR e c x ^ 4) + ∫ x : ℝ, hilbR e a x ^ 4) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add i2 hha,
        MeasureTheory.integral_add i1 hsc, MeasureTheory.integral_const_mul]
    rw [← e2]
    exact MeasureTheory.integral_mono hT i4 fun x => bdT _ _ _ _ Real.pi_pos
  have hK : (2 * (∫ x : ℝ, (stepR e c x * hilbR e a x + tfun e a c x / Real.pi) ^ 2)
        + ∫ x : ℝ, stepR e c x ^ 4) + ∫ x : ℝ, hilbR e a x ^ 4 ≤
      174 * ((∫ x : ℝ, stepR e a x ^ 4) + ∫ x : ℝ, stepR e c x ^ 4) := by
    linarith
  calc ∫ x : ℝ, tfun e a c x ^ 2 ≤ _ := hT2
    _ ≤ Real.pi ^ 2 * (174 * ((∫ x : ℝ, stepR e a x ^ 4) + ∫ x : ℝ, stepR e c x ^ 4)) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

end Cald3

end

end QueueByStack.Analysis
