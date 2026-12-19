import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

namespace Packets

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

/-- The factor 4 avoids truncated subtraction for D = 1. -/
def Bound : Prop :=
  ∀ D : ℕ, 1 ≤ D →
    ∃ (R C : Type) (_ : Finite R) (_ : Finite C) (E : R → C → Prop),
      Nonempty (Decomp E (256*D^5)) ∧
      ∀ q, Layout E q → 2^D ≤ 4*q

/-- Every fixed polynomial envelope is exceeded at all sufficiently large widths. -/
def BeyondPowers : Prop :=
  ∀ C d : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ (R S : Type) (_ : Finite R) (_ : Finite S) (E : R → S → Prop),
      Nonempty (Decomp E k) ∧ ∀ q, Layout E q → C*k^d < q

end Packets

def Claim : Prop := Packets.Bound ∧ Packets.BeyondPowers
