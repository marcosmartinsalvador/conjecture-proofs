import Mathlib

/-!
Sorting `n` items in `k` rounds of comparisons (Häggkvist and Hell 1981).

An order of the items is a permutation `σ` of `Fin n`: `σ x` is the place of item `x`.
All comparisons of a round are asked at once. Round `i` asks the edges of a graph `Q i σ`,
which may depend only on the answers to the rounds before it.
-/

namespace Rounds

/-- The orders `σ` and `τ` answer every comparison in `G` in the same way. -/
def SameAnswers {n : ℕ} (G : SimpleGraph (Fin n)) (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, G.Adj x y → (σ x < σ y ↔ τ x < τ y)

/-- Some algorithm sorts `n` items in `k` rounds with at most `m` comparisons in all, for every order. -/
def SortsInRounds (k n : ℕ) (m : ℝ) : Prop :=
  ∃ Q : Fin k → Equiv.Perm (Fin n) → SimpleGraph (Fin n),
    (∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ) ∧
    (∀ σ τ, (∀ i, SameAnswers (Q i σ) σ τ) → σ = τ) ∧
    ∀ σ, ∑ i, ((Q i σ).edgeSet.ncard : ℝ) ≤ m

end Rounds

open Rounds

/-- For every fixed number `k ≥ 1` of rounds, the fewest comparisons that always sort `n` items in `k` rounds
are of the order `n ^ (1 + 1/k) * (log n) ^ (1 - 1/k)`. -/
def Claim : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    SortsInRounds k n (C * ((n : ℝ) ^ (1 + 1 / k : ℝ) * (Real.log n) ^ (1 - 1 / k : ℝ))) ∧
    ∀ m : ℝ, SortsInRounds k n m → c * ((n : ℝ) ^ (1 + 1 / k : ℝ) * (Real.log n) ^ (1 - 1 / k : ℝ)) ≤ m
