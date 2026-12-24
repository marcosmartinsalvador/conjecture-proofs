import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.End

/-!
The shuffle-exchange conjecture (Stone 1971, Beneš 1975), in the group form of the Open Problem Garden:
for all `k, n ≥ 2`, every permutation of the `k^n` words of length `n` over `k` letters lies in `(σ𝔊)^(2n-1)`. Here `σ` is
the perfect shuffle `x₁x₂…xₙ ↦ x₂…xₙx₁`, and the exchange group `𝔊` consists of the permutations of the words
that preserve the first `n - 1` letters. The case `k = 2` is the original one: `2^n` inputs and two-way switches.
-/

open scoped Pointwise

namespace ShuffleExchange

/-- Words of length `n` over an alphabet of `k` letters. -/
abbrev Word (k n : ℕ) : Type := Fin n → Fin k

/-- The perfect shuffle `σ(x₁x₂…xₙ) = x₂…xₙx₁`. -/
def shuffle (k n : ℕ) : Equiv.Perm (Word k n) := (finRotate n).symm.arrowCongr (Equiv.refl (Fin k))

/-- The exchange group `𝔊`: all permutations of the words that preserve the first `n - 1` letters. -/
def exchange (k n : ℕ) : Set (Equiv.Perm (Word k n)) :=
  {g | ∀ (x : Word k n) (i : Fin n), i.val + 1 < n → g x i = x i}

/-- `(σ𝔊)^d`: the permutations that `d` stages of shuffles and exchanges realise. -/
def stages (k n d : ℕ) : Set (Equiv.Perm (Word k n)) := ({shuffle k n} * exchange k n) ^ d

end ShuffleExchange

/-- The conjecture is false for `k = 2` and every `n ≥ 5`, and for every `k ≥ 3` and every `n ≥ 3`:
some permutation needs more than `2n - 1` stages. -/
def Claim : Prop :=
  (∀ n : ℕ, 5 ≤ n → ShuffleExchange.stages 2 n (2 * n - 1) ≠ Set.univ) ∧
  (∀ k n : ℕ, 3 ≤ k → 3 ≤ n → ShuffleExchange.stages k n (2 * n - 1) ≠ Set.univ)
