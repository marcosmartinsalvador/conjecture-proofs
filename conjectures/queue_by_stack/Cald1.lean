import conjectures.queue_by_stack.HPlane3
import conjectures.queue_by_stack.Prim1

/-!
# Calderón's estimate, part 1: the `L²` norm of the primitive on a line `Im z = ε`

With `F_a = cauchyStep e a`, `F_c = cauchyStep e c`, `P = prim e a c` (so `P' = F_a' F_c`):

`|P'|² ≤ ½ (|(F_a²)'|² + 2 |(F_a F_c)'|² + |(F_c²)'|²)`.

Indeed with `A = F_a' F_c`, `B = F_a F_c'`, `p = |F_a F_a'|`, `q = |F_c F_c'|` (so `pq = |A||B|`)
the right side is `2p² + |A + B|² + 2q² ≥ 4|A||B| + (|A| - |B|)² ≥ |A|²`.

By `HPlane3.lp_compare`, for every `ε > 0`:
`∫ |P(x+iε)|² dx ≤ ½ ∫ (|F_a(x+iε)|² + |F_c(x+iε)|²)² dx`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

namespace Cald1

private theorem real_ineq {x y x' y' n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x')
    (hy' : 0 ≤ y') (hn : |x' * y - x * y'| ≤ n) :
    (x' * y) ^ 2 ≤ 1 / 2 * ((2 * (x * x')) ^ 2 + 2 * n ^ 2 + (2 * (y * y')) ^ 2) := by
  have h1 : (x' * y - x * y') ^ 2 ≤ n ^ 2 := by
    rw [← sq_abs (x' * y - x * y')]
    exact pow_le_pow_left₀ (abs_nonneg _) hn 2
  nlinarith [sq_nonneg (x * x' - y * y'), mul_nonneg (mul_nonneg hx hy) (mul_nonneg hx' hy'),
    mul_nonneg hx' hy, mul_nonneg hx hy']

private theorem complex_ineq (F G F' G' : ℂ) :
    ‖F' * G‖ ^ 2 ≤ 1 / 2 * (‖F' * F + F * F'‖ ^ 2 + 2 * ‖F' * G + F * G'‖ ^ 2 +
      ‖G' * G + G * G'‖ ^ 2) := by
  have e1 : F' * F + F * F' = 2 * (F * F') := by ring
  have e2 : G' * G + G * G' = 2 * (G * G') := by ring
  rw [e1, e2]
  have hn : |‖F'‖ * ‖G‖ - ‖F‖ * ‖G'‖| ≤ ‖F' * G + F * G'‖ := by
    have := abs_norm_sub_norm_le (F' * G) (-(F * G'))
    simpa [norm_mul, norm_neg, sub_neg_eq_add] using this
  have := real_ineq (norm_nonneg F) (norm_nonneg G) (norm_nonneg F') (norm_nonneg G') hn
  simpa [norm_mul, mul_pow, Complex.norm_ofNat] using this

theorem deriv_sq_le (e a c : ι → ℝ) (hc : ∑ l, c l = 0) {z : ℂ} (hz : 0 < z.im) :
    ‖deriv (prim e a c) z‖ ^ 2 ≤
      1 / 2 * (‖deriv (fun w => cauchyStep e a w * cauchyStep e a w) z‖ ^ 2 +
        2 * ‖deriv (fun w => cauchyStep e a w * cauchyStep e c w) z‖ ^ 2 +
        ‖deriv (fun w => cauchyStep e c w * cauchyStep e c w) z‖ ^ 2) := by
  rw [Prim1.deriv_prim e a c hc hz]
  have hF := CStep1.hasDerivAt_cauchyStep e a hz
  have hG := CStep1.hasDerivAt_cauchyStep e c hz
  rw [(hF.fun_mul hF).deriv, (hF.fun_mul hG).deriv, (hG.fun_mul hG).deriv]
  exact complex_ineq _ _ _ _

theorem integrable_prim_line_sq (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0)
    {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (fun x : ℝ => ‖prim e a c ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) := by
  exact HPlane3.integrable_line_sq (Prim1.decays_prim e a c ha hc) hε

theorem integrable_cauchyStep_line (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0)
    {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (fun x : ℝ =>
      (‖cauchyStep e a ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 +
        ‖cauchyStep e c ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) ^ 2) := by
  have hFF := HPlane3.integrable_line_sq (HPlane1.decays_mul (CStep2.decays_cauchyStep e a ha)
    (CStep2.decays_cauchyStep e a ha)) hε
  have hFG := HPlane3.integrable_line_sq (HPlane1.decays_mul (CStep2.decays_cauchyStep e a ha)
    (CStep2.decays_cauchyStep e c hc)) hε
  have hGG := HPlane3.integrable_line_sq (HPlane1.decays_mul (CStep2.decays_cauchyStep e c hc)
    (CStep2.decays_cauchyStep e c hc)) hε
  refine ((hFF.add (hFG.const_mul 2)).add hGG).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, norm_mul]
  ring

theorem prim_line_le (e a c : ι → ℝ) (ha : ∑ k, a k = 0) (hc : ∑ l, c l = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ x : ℝ, ‖prim e a c ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 ≤
      1 / 2 * ∫ x : ℝ, (‖cauchyStep e a ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 +
        ‖cauchyStep e c ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) ^ 2 := by
  have hdA := CStep2.decays_cauchyStep e a ha
  have hdC := CStep2.decays_cauchyStep e c hc
  have key := HPlane3.lp_compare (Prim1.decays_prim e a c ha hc) (HPlane1.decays_mul hdA hdA)
    (HPlane1.decays_mul hdA hdC) (HPlane1.decays_mul hdC hdC)
    (fun z hz => deriv_sq_le e a c hc hz) hε
  have hFF := HPlane3.integrable_line_sq (HPlane1.decays_mul hdA hdA) hε
  have hFG := HPlane3.integrable_line_sq (HPlane1.decays_mul hdA hdC) hε
  have hGG := HPlane3.integrable_line_sq (HPlane1.decays_mul hdC hdC) hε
  have heq : (fun x : ℝ => (‖cauchyStep e a ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 +
        ‖cauchyStep e c ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) ^ 2) =
      fun x : ℝ => (‖cauchyStep e a ((x : ℂ) + (ε : ℂ) * I) *
          cauchyStep e a ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 +
        2 * ‖cauchyStep e a ((x : ℂ) + (ε : ℂ) * I) *
          cauchyStep e c ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2) +
        ‖cauchyStep e c ((x : ℂ) + (ε : ℂ) * I) *
          cauchyStep e c ((x : ℂ) + (ε : ℂ) * I)‖ ^ 2 := by
    funext x
    simp only [norm_mul]
    ring
  have h1 := MeasureTheory.integral_add (hFF.add (hFG.const_mul 2)) hGG
  have h2 := MeasureTheory.integral_add hFF (hFG.const_mul 2)
  simp only [Pi.add_apply] at h1 h2
  rw [heq, h1, h2, MeasureTheory.integral_const_mul]
  exact key

end Cald1

end

end QueueByStack.Analysis
