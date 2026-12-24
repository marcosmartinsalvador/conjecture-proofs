import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

namespace GrzesikOne

open Finset Matrix

/-- A walk that always follows one of `d` arcs at random has a stationary distribution. -/
theorem exists_stationary {V : Type} [Fintype V] [Nonempty V] (A : V → V → ℝ) (d : ℝ)
    (hA : ∀ x y, 0 ≤ A x y) (hd : ∀ x, ∑ y, A x y = d) :
    ∃ p : V → ℝ, (∀ x, 0 ≤ p x) ∧ (0 < ∑ x, p x ^ 2) ∧ ∀ y, ∑ x, p x * A x y = d * p y := by
  classical
  let M : Matrix V V ℝ := Matrix.of A - d • (1 : Matrix V V ℝ)
  have hdet : M.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      obtain ⟨x⟩ := ‹Nonempty V›
      exact one_ne_zero (congrFun h x)
    · funext x
      change ∑ y, M x y * 1 = 0
      have : ∀ y, M x y * 1 = A x y - d * (if x = y then 1 else 0) := by
        intro y; simp [M, Matrix.one_apply]
      simp only [this, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, hd x]
      ring
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hst : ∀ y, ∑ x, v x * A x y = d * v y := by
    intro y
    have h0 : ∑ x, v x * M x y = 0 := congrFun hv y
    have : ∀ x, v x * M x y = v x * A x y - d * (if x = y then v x else 0) := by
      intro x
      by_cases h : x = y
      · subst h; simp [M]; ring
      · simp [M, h]
    simp only [this, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at h0
    linarith
  have hd0 : 0 ≤ d := by
    obtain ⟨x⟩ := ‹Nonempty V›
    rw [← hd x]; exact sum_nonneg fun y _ => hA x y
  have hle : ∀ y ∈ (univ : Finset V), d * |v y| ≤ ∑ x, |v x| * A x y := by
    intro y _
    calc d * |v y| = |d * v y| := by rw [abs_mul, abs_of_nonneg hd0]
      _ = |∑ x, v x * A x y| := by rw [hst y]
      _ ≤ ∑ x, |v x * A x y| := abs_sum_le_sum_abs _ _
      _ = ∑ x, |v x| * A x y := by
          refine sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hA x y)]
  have htot : ∑ y, d * |v y| = ∑ y, ∑ x, |v x| * A x y := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, hd x, mul_comm]
  have heq := (sum_eq_sum_iff_of_le hle).mp htot
  refine ⟨fun x => |v x|, fun x => abs_nonneg _, ?_, fun y => (heq y (mem_univ y)).symm⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv0
  refine sum_pos' (fun x _ => by positivity) ⟨x, mem_univ x, ?_⟩
  have : 0 < |v x| := abs_pos.mpr hx
  positivity

end GrzesikOne
