import Mathlib

/-!
# Colouring a set so that `k` orders of it all stay balanced

Colour `n` elements with `+1` and `-1`. For `k` given orders `π 0, …, π (k - 1)` of the elements, how small can one keep all the
sums over the first `i` elements of every order? Spencer, Srinivasan and Tetali: always at most a constant times `√k * log n`.
For large `k` only `√k` and `log n` were known from below, and the survey of Bansal and Nikolov (arXiv 2608.00140, section 3.4)
says that "it is consistent with current knowledge that this bound can be improved to O(√k + log n)".
The claim: some `k` orders need a constant times `√(k * (1 + log (n / k)))`, so `√k + log n` is not enough.
-/

namespace PermDisc

/-- The sum of the colours of the first `i` elements in the order `π 0, π 1, …, π (n - 1)`. -/
def prefixSum {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ℤ) (i : ℕ) : ℤ :=
  ∑ a : Fin n, if (a : ℕ) < i then x (π a) else 0

/-- Some colouring with `+1` and `-1` keeps every prefix sum of all the `k` orders between `-D` and `D`. -/
def Balanced {k n : ℕ} (π : Fin k → Equiv.Perm (Fin n)) (D : ℝ) : Prop :=
  ∃ x : Fin n → ℤ, (∀ a, x a = 1 ∨ x a = -1) ∧ ∀ j i, |(prefixSum (π j) x i : ℝ)| ≤ D

end PermDisc

open PermDisc

/-- First part: for all `3 ≤ k ≤ n` there are `k` orders of `n` elements that need at least `c * √(k * (1 + log (n / k)))`.
Second part: no constant times `√k + log n` is enough for all `k` orders of `n` elements, not even for `k ≤ n`. -/
def Claim : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, 3 ≤ k → k ≤ n → ∃ π : Fin k → Equiv.Perm (Fin n), ∀ D : ℝ,
      Balanced π D → c * √(k * (1 + Real.log (n / k))) ≤ D) ∧
  ¬ ∃ C : ℝ, ∀ k n : ℕ, 1 ≤ k → k ≤ n → ∀ π : Fin k → Equiv.Perm (Fin n), Balanced π (C * (√k + Real.log n))
