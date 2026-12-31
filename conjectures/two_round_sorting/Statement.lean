import Mathlib

/-!
Sorting `n` items in two rounds of comparisons (Häggkvist and Hell 1981).

An order of the items is a permutation `σ` of `Fin n`: `σ x` is the place of item `x`.
All comparisons of a round are asked at once. The first round asks the edges of a graph `G`;
the second round asks the edges of `H σ`, which may depend only on the answers to the first.
-/

namespace TwoRound

/-- The orders `σ` and `τ` answer every comparison in `G` in the same way. -/
def SameAnswers {n : ℕ} (G : SimpleGraph (Fin n)) (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, G.Adj x y → (σ x < σ y ↔ τ x < τ y)

/-- Some algorithm sorts `n` items in two rounds with at most `m` comparisons for every order. -/
def SortsInTwoRounds (n : ℕ) (m : ℝ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (H : Equiv.Perm (Fin n) → SimpleGraph (Fin n)),
    (∀ σ τ, SameAnswers G σ τ → H σ = H τ) ∧
    (∀ σ τ, SameAnswers G σ τ → SameAnswers (H σ) σ τ → σ = τ) ∧
    ∀ σ, (G.edgeSet.ncard : ℝ) + (H σ).edgeSet.ncard ≤ m

end TwoRound

open TwoRound

/-- The fewest comparisons that always sort `n` items in two rounds are of the order `n ^ (3/2) * √(log n)`. -/
def Claim : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    SortsInTwoRounds n (C * ((n : ℝ) ^ (3 / 2 : ℝ) * √(Real.log n))) ∧
    ∀ m : ℝ, SortsInTwoRounds n m → c * ((n : ℝ) ^ (3 / 2 : ℝ) * √(Real.log n)) ≤ m
