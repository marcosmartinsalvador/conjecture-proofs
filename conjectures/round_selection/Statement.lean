import Mathlib

/-!
Finding one thing of a given place, for example the middle one, among `n` things in `k` rounds of comparisons.

An order of the things is a permutation `σ` of `Fin n`: `σ x` is the place of thing `x`.
All comparisons of a round are asked at once. Round `i` asks the edges of a graph `Q i σ`,
which may depend only on the answers to the rounds before it.
-/

namespace Rounds

/-- The orders `σ` and `τ` answer every comparison in `G` in the same way. -/
def SameAnswers {n : ℕ} (G : SimpleGraph (Fin n)) (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, G.Adj x y → (σ x < σ y ↔ τ x < τ y)

/-- Some method finds the thing at place `t` in `k` rounds with at most `m` comparisons in all, for every order. -/
def SelectsInRounds (k n : ℕ) (t : Fin n) (m : ℝ) : Prop :=
  ∃ Q : Fin k → Equiv.Perm (Fin n) → SimpleGraph (Fin n),
    (∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ) ∧
    (∀ σ τ, (∀ i, SameAnswers (Q i σ) σ τ) → σ.symm t = τ.symm t) ∧
    ∀ σ, ∑ i, ((Q i σ).edgeSet.ncard : ℝ) ≤ m

end Rounds

open Rounds

/-- For every fixed number `k ≥ 1` of rounds, the fewest comparisons that always find the middle one of `n` things
in `k` rounds are of the order `n ^ (1 + 1 / (2 ^ k - 1)) * (log n) ^ (1 - 1 / (2 ^ k - 1))`.
So many are enough for every other place too. -/
def Claim : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    (∀ t : Fin n, SelectsInRounds k n t
      (C * ((n : ℝ) ^ (1 + 1 / (2 ^ k - 1) : ℝ) * (Real.log n) ^ (1 - 1 / (2 ^ k - 1) : ℝ)))) ∧
    ∀ t : Fin n, (t : ℕ) = n / 2 → ∀ m : ℝ, SelectsInRounds k n t m →
      c * ((n : ℝ) ^ (1 + 1 / (2 ^ k - 1) : ℝ) * (Real.log n) ^ (1 - 1 / (2 ^ k - 1) : ℝ)) ≤ m
