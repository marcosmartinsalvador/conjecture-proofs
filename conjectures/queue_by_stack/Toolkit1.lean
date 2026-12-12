import conjectures.queue_by_stack.Lists

/-!
# Toolkit, part 1: the unit-cell average of the Hilbert transform of a unit step function

For `v : Fin N → ℂ` and `i : ℕ`,
`∫_i^{i+1} unitHilbert N v = ∑ j, kappa (i - j) * v j`
(the Hilbert-transform part of the written proof, first paragraph), from `∫ log |t - k| = Φ(i+1-k) - Φ(i-k) - 1` on a unit
interval and summation by parts.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace Toolkit1

/-- Summation by parts against the jumps of a step function. -/
theorem sum_jump_mul {N : ℕ} (v : Fin N → ℂ) (G : ℕ → ℂ) :
    ∑ k : Fin (N + 1), jump v k * G k.val = ∑ j : Fin N, v j * (G j.val - G (j.val + 1)) := by
  unfold jump
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    simp
  · rw [Fin.sum_univ_succ]
    simp

theorem sum_jump {N : ℕ} (v : Fin N → ℂ) : ∑ k : Fin (N + 1), jump v k = 0 := by
  have := sum_jump_mul v (fun _ => 1)
  simpa using this

theorem log_abs_sub_intervalIntegrable (a b c : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.log |t - c|) MeasureTheory.volume a b := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := a - c) (b := b - c)).comp_sub_right c
  simp only [sub_add_cancel] at h
  simpa only [Real.log_abs] using h

theorem integral_log_abs_sub (a c : ℝ) :
    ∫ t in a..(a + 1), Real.log |t - c| = Phi (a + 1 - c) - Phi (a - c) - 1 := by
  simp only [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_right (fun t => Real.log t) c, integral_log]
  unfold Phi
  simp only [Real.log_abs]
  ring

theorem unitHilbert_eq (N : ℕ) (v : Fin N → ℂ) (t : ℝ) :
    unitHilbert N v t =
      ∑ k : Fin (N + 1), ((1 / Real.pi : ℝ) : ℂ) * jump v k * ((Real.log |t - k.val| : ℝ) : ℂ) := by
  unfold unitHilbert stepHilbert
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem term_intervalIntegrable {N : ℕ} (v : Fin N → ℂ) (k : Fin (N + 1)) (a b : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => ((1 / Real.pi : ℝ) : ℂ) * jump v k * ((Real.log |t - k.val| : ℝ) : ℂ))
      MeasureTheory.volume a b := by
  have h := log_abs_sub_intervalIntegrable a b (k.val : ℝ)
  have h2 : IntervalIntegrable (fun t : ℝ => ((Real.log |t - k.val| : ℝ) : ℂ))
      MeasureTheory.volume a b :=
    ⟨h.1.ofReal, h.2.ofReal⟩
  exact h2.const_mul _

theorem unitHilbert_intervalIntegrable (N : ℕ) (v : Fin N → ℂ) (a b : ℝ) :
    IntervalIntegrable (unitHilbert N v) MeasureTheory.volume a b := by
  have : unitHilbert N v = ∑ k : Fin (N + 1), fun t : ℝ =>
      ((1 / Real.pi : ℝ) : ℂ) * jump v k * ((Real.log |t - k.val| : ℝ) : ℂ) := by
    funext t
    rw [unitHilbert_eq, Finset.sum_apply]
  rw [this]
  exact IntervalIntegrable.sum _ fun k _ => term_intervalIntegrable v k a b

theorem unitHilbert_measurable (N : ℕ) (v : Fin N → ℂ) : Measurable (unitHilbert N v) := by
  have : unitHilbert N v = fun t => ∑ k : Fin (N + 1),
      ((1 / Real.pi : ℝ) : ℂ) * jump v k * ((Real.log |t - k.val| : ℝ) : ℂ) := by
    funext t
    rw [unitHilbert_eq]
  rw [this]
  fun_prop

theorem pi_kappa (i j : ℕ) :
    Phi ((i : ℝ) + 1 - j) - Phi ((i : ℝ) - j) - 1 - (Phi ((i : ℝ) + 1 - (j + 1 : ℕ)) -
      Phi ((i : ℝ) - (j + 1 : ℕ)) - 1) = Real.pi * kappa ((i : ℤ) - (j : ℤ)) := by
  unfold kappa
  rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  push_cast
  have e1 : (i : ℝ) + 1 - (j + 1) = (i : ℝ) - j := by ring
  have e2 : (i : ℝ) - (j + 1) = (i : ℝ) - j - 1 := by ring
  rw [e1, e2]
  ring_nf

end Toolkit1

open Toolkit1 in
/-- The unit-cell average of the Hilbert transform of a unit step function. -/
theorem integral_unitHilbert (N : ℕ) (v : Fin N → ℂ) (i : ℕ) :
    ∫ t in (i : ℝ)..((i : ℝ) + 1), unitHilbert N v t =
      ∑ j : Fin N, ((kappa ((i : ℤ) - (j.val : ℤ)) : ℝ) : ℂ) * v j := by
  simp_rw [unitHilbert_eq]
  rw [intervalIntegral.integral_finsetSum fun k _ => term_intervalIntegrable v k _ _]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_log_abs_sub]
  have := sum_jump_mul v
    (fun k : ℕ => ((Phi ((i : ℝ) + 1 - k) - Phi ((i : ℝ) - k) - 1 : ℝ) : ℂ))
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_sub, pi_kappa i j.val]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end

end QueueByStack.Analysis
