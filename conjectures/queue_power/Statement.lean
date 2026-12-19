import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

namespace QueuePower

/-- A bipartite graph has disjoint parts R and C and incidences E.
A bag is given by its row and column sets. The parent of every
nonroot has smaller depth. Every vertex has a home bag, and any
other bag containing it has a parent containing it. -/
structure Decomp {R C : Type} (E : R → C → Prop) (k : ℕ) where
  Node : Type
  finite : Finite Node
  root : Node
  parent : Node → Node
  depth : Node → ℕ
  rootParent : parent root = root
  down : ∀ i, i ≠ root → depth (parent i) < depth i
  rows : Node → Finset R
  cols : Node → Finset C
  bound : ∀ i, (rows i).card + (cols i).card ≤ k+1
  cover : ∀ x y, E x y → ∃ i, x ∈ rows i ∧ y ∈ cols i
  rowTree : ∀ x, ∃ t, x ∈ rows t ∧
    ∀ i, x ∈ rows i → i ≠ t → i ≠ root ∧ x ∈ rows (parent i)
  colTree : ∀ y, ∃ t, y ∈ cols t ∧
    ∀ i, y ∈ cols i → i ≠ t → i ≠ root ∧ y ∈ cols (parent i)

/-- Distinct vertex positions, and no two edges in the same queue
with one strictly inside the other. The arguments of col are always
the row first and the column second, regardless of vertex order. -/
def Layout {R C : Type} (E : R → C → Prop) (q : ℕ) : Prop :=
  ∃ (pos : R ⊕ C → ℕ) (col : R → C → ℕ), Function.Injective pos ∧
    (∀ x y, E x y → col x y < q) ∧
    ∀ x y u v, E x y → E u v → col x y = col u v →
      ¬ (min (pos (.inl x)) (pos (.inr y)) < min (pos (.inl u)) (pos (.inr v)) ∧
         max (pos (.inl u)) (pos (.inr v)) < max (pos (.inl x)) (pos (.inr y)))

end QueuePower

/-- Take m = ceil(log₂ k) for sufficiently large k. -/
def QueuePower.Bound : Prop :=
  ∀ k m : ℕ, 2 ≤ m → 20 ≤ k → 4*(2*m+2) ≤ k → k ≤ 2^m →
    ∃ (R C : Type) (_ : Finite R) (_ : Finite C) (E : R → C → Prop),
      Nonempty (QueuePower.Decomp E k) ∧
      ∀ q, QueuePower.Layout E q → k*k ≤ 120*m*q

/-- The requested fixed power, with ε = 1/2, in integer form. -/
def QueuePower.Power : Prop :=
  ∀ k : ℕ, 2^32 ≤ k →
    ∃ (R C : Type) (_ : Finite R) (_ : Finite C) (E : R → C → Prop),
      Nonempty (QueuePower.Decomp E k) ∧
      ∀ q, QueuePower.Layout E q → k^3 ≤ q^2

def Claim : Prop := QueuePower.Bound ∧ QueuePower.Power
