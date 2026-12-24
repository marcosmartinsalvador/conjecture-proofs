import conjectures.shuffle_exchange.Statement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.NAry
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Small facts that would fail if a definition were wrong. They are not used in the proof. -/

open scoped Pointwise

namespace ShuffleExchange

example : shuffle 2 3 ![1, 0, 0] = ![0, 0, 1] := by decide
example : shuffle 2 3 ![0, 1, 0] = ![1, 0, 0] := by decide

/-- In the exchange group: swap the last letter of one pair of words. -/
example : (Equiv.swap ![0, 0] ![0, 1] : Equiv.Perm (Word 2 2)) ∈ exchange 2 2 := by
  intro x i; revert x i; decide
/-- Not in the exchange group: the first letter changes. -/
example : (Equiv.swap ![0, 0] ![1, 0] : Equiv.Perm (Word 2 2)) ∉ exchange 2 2 := by
  intro h; exact absurd (h ![0, 0] 0 (by decide)) (by decide)

/-- The conjecture holds for `k = n = 2`: three stages do everything, and two do not. -/
def ex22 : Finset (Equiv.Perm (Word 2 2)) := {g | ∀ (x : Word 2 2) (i : Fin 2), i.val + 1 < 2 → g x i = x i}
lemma coe_ex22 : (ex22 : Set (Equiv.Perm (Word 2 2))) = exchange 2 2 := by ext; simp [ex22, exchange]

theorem three_stages : stages 2 2 3 = Set.univ := by
  have : ({shuffle 2 2} * ex22) ^ 3 = Finset.univ := by decide +kernel
  rw [stages, ← coe_ex22, ← Finset.coe_singleton, ← Finset.coe_mul, ← Finset.coe_pow, this, Finset.coe_univ]
theorem two_stages : stages 2 2 2 ≠ Set.univ := by
  have : ({shuffle 2 2} * ex22) ^ 2 ≠ Finset.univ := by decide +kernel
  rw [stages, ← coe_ex22, ← Finset.coe_singleton, ← Finset.coe_mul, ← Finset.coe_pow]
  exact fun h => this (Finset.coe_eq_univ.1 h)

end ShuffleExchange
