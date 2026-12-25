import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
Pósa's conjecture (1962): every graph on `n ≥ 3` points in which every point has at least `2n/3`
neighbours contains the square of a Hamilton cycle.

The definitions and the statement are those of `formal-conjectures`
(`posa_seymour_conjecture.variants.posa`, pull request 11329, 22 December 2026).
-/

/-- The cyclic distance between two indices in `Fin n`. -/
def cyclicDist {n : ℕ} (i j : Fin n) : ℕ :=
  let d := if i.val ≤ j.val then j.val - i.val else i.val - j.val
  min d (n - d)

/-- `G` contains the `k`-th power of a Hamilton cycle: its points can be put in a round order in
which any two different points at cyclic distance at most `k` are joined. -/
def ContainsHamiltonCyclePower {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin (Fintype.card V) ≃ V,
    ∀ i j : Fin (Fintype.card V), i ≠ j → cyclicDist i j ≤ k → G.Adj (f i) (f j)

/-- Pósa's conjecture (1962), for every `n ≥ 3`. -/
def Claim : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V →
    (∀ v : V, 2 * Fintype.card V ≤ 3 * G.degree v) →
    ContainsHamiltonCyclePower G 2
