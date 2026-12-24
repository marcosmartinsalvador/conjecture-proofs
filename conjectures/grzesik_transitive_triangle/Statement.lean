import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-- An oriented graph: a digraph without loops and without two opposite arcs. -/
def Digraph.IsOrientedGraph {V : Type} (D : Digraph V) : Prop :=
  ∀ x y, D.Adj x y → ¬ D.Adj y x

/-- A transitive tournament on three vertices: arcs `x → y`, `y → z` and `x → z`. -/
def Digraph.HasTransitiveTriangle {V : Type} (D : Digraph V) : Prop :=
  ∃ x y z, D.Adj x y ∧ D.Adj y z ∧ D.Adj x z

/-- A directed cycle of length `m`: different vertices `v 0 → v 1 → ⋯ → v (m - 1) → v 0`. -/
def Digraph.HasDirectedCycle {V : Type} (D : Digraph V) (m : ℕ) : Prop :=
  ∃ v : ZMod m → V, Function.Injective v ∧ ∀ i, D.Adj (v i) (v (i + 1))

/-- The number of arcs out of `x`. -/
noncomputable def Digraph.outDegree {V : Type} (D : Digraph V) (x : V) : ℕ :=
  {y | D.Adj x y}.ncard

/-- **Grzesik's conjecture (2017) for `k = 1`.** Every oriented graph on `n` vertices without a
directed cycle of length at most `l` and without a transitive tournament on three vertices has
minimum out-degree at most `n / (l + 1)`: some vertex has at most that many arcs going out. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V) (l : ℕ),
    D.IsOrientedGraph → ¬ D.HasTransitiveTriangle →
    (∀ m, 1 ≤ m → m ≤ l → ¬ D.HasDirectedCycle m) →
    ∃ x, (l + 1) * D.outDegree x ≤ Fintype.card V
