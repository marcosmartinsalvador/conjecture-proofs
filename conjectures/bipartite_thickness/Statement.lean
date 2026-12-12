import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Fintype.Prod

/-!
Thickness of complete bipartite graphs, Gross–Harary Problem 4.1.
The proposed ceiling is attained and is a lower bound for every
partition into layers admitting continuous plane drawings.
-/

namespace BT
open Finset Set

abbrev Point := ℝ × ℝ

/-- A plane drawing of a bipartite edge set on the given vertex sets.
The images of the two ends of each simple continuous arc are prescribed.
Its interior avoids all vertices and all other edge interiors. -/
def Plane {m n : ℕ} (A : Finset (Fin m × Fin n)) : Prop :=
  ∃ (row : Fin m → Point) (col : Fin n → Point)
    (arc : Fin m × Fin n → ℝ → Point),
    Function.Injective row ∧ Function.Injective col ∧
    (∀ x y, row x ≠ col y) ∧
    (∀ e ∈ A, ContinuousOn (arc e) (Icc 0 1) ∧ Set.InjOn (arc e) (Icc 0 1) ∧
      arc e 0 = row e.1 ∧ arc e 1 = col e.2 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (∀ x, arc e t ≠ row x) ∧ (∀ y, arc e t ≠ col y)) ∧
    ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      arc e t ≠ arc f u

/-- Each of the mn edges has one layer, drawn independently of the rest. -/
def Layers (m n k : ℕ) : Prop :=
  ∃ colour : Fin m × Fin n → Fin k, ∀ i : Fin k,
    Plane (Finset.univ.filter (fun e => colour e = i))

/-- The ceiling of mn / (2(m+n-2)) on the domain of the problem. -/
def bound (m n : ℕ) := (m*n + (2*(m+n-2)-1)) / (2*(m+n-2))

end BT

def Claim : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → 3 ≤ m+n →
    BT.Layers m n (BT.bound m n) ∧
    (∀ k, BT.Layers m n k → BT.bound m n ≤ k)
