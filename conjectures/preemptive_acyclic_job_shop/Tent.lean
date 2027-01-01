import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The law of the delays that are still open

`tent L v` is the number of ways to write `v = a + b` with `0 ≤ a, b < L`. So `tent L v / L ^ 2` is
the chance that two independent uniform numbers below `L` add up to `v`.
-/

namespace JobShop

open Finset

/-- The number of `(a, b)` with `0 ≤ a, b < L` and `a + b = v`. -/
def tent (L v : ℤ) : ℤ := max 0 (min (v + 1) (2 * L - 1 - v))

theorem tent_nonneg (L v : ℤ) : 0 ≤ tent L v := le_max_left _ _

theorem tent_le {L : ℤ} (hL : 0 ≤ L) (v : ℤ) : tent L v ≤ L := by unfold tent; omega

theorem tent_lip (L v v' : ℤ) : |tent L v - tent L v'| ≤ |v - v'| := by
  unfold tent; rw [abs_le]; have := abs_nonneg (v - v'); have := le_abs_self (v - v')
  have := neg_abs_le (v - v'); constructor <;> omega

theorem tent_zero {L v : ℤ} (h : v < 0 ∨ 2 * L ≤ v) : tent L v = 0 := by unfold tent; omega

/-- One if `0 ≤ v < L`, else zero. -/
def step01 (L v : ℤ) : ℤ := if 0 ≤ v ∧ v < L then 1 else 0

theorem sum_step01 (L v : ℤ) (n : ℕ) (h : (n : ℤ) ≤ L) :
    ∑ a ∈ range n, step01 L (v - a) = max 0 (min (n : ℤ) (v + 1) - max 0 (v - L + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (by push_cast at h; omega)]
    unfold step01
    push_cast at h ⊢
    split_ifs <;> omega

theorem tent_eq_sum (L : ℕ) (v : ℤ) : tent L v = ∑ a ∈ range L, step01 L (v - a) := by
  rw [sum_step01 _ _ _ le_rfl]; unfold tent; omega

theorem step01_mul (L : ℕ) (b : ℕ) (v : ℤ) :
    step01 ((b * L : ℕ) : ℤ) v = ∑ d ∈ range b, step01 L (v - d * L) := by
  induction b with
  | zero => simp [step01]
  | succ b ih =>
    rw [sum_range_succ, ← ih]
    unfold step01
    push_cast
    rw [add_mul, one_mul]
    generalize hB : (b : ℤ) * L = B
    have : 0 ≤ B := by rw [← hB]; positivity
    split_ifs <;> omega

theorem sum_range_mul_split (L b : ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ range (b * L), f a = ∑ d ∈ range b, ∑ a ∈ range L, f (d * L + a) := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ, ← ih, add_mul, one_mul, sum_range_add]

/-- The first digits of two uniform numbers are uniform, and what is left is uniform again. -/
theorem tent_mul (L b : ℕ) (v : ℤ) :
    tent ((b * L : ℕ) : ℤ) v = ∑ d ∈ range b, ∑ d' ∈ range b, tent L (v - ((d + d' : ℕ) : ℤ) * L) := by
  rw [tent_eq_sum, sum_range_mul_split]
  refine sum_congr rfl fun d _ => ?_
  simp only [step01_mul, tent_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d' _ => sum_congr rfl fun a _ => ?_
  congr 1; push_cast; ring

end JobShop
