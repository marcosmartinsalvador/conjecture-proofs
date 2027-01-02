import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card

/-! Linear treewidth and pathwidth sparsifiers (Antoine Amarilli, List of open questions).

"Does there exist a constant `c` such that every graph `G` has a subcubic subgraph `G'` with
`tw(G') ≥ tw(G) / c`?" The same question is asked for pathwidth. The answer is no to both, also
when 3 is replaced by any other bound `Δ` on the degrees. -/

namespace SubcubicTreewidth

open SimpleGraph

/-- A tree decomposition of `G`: a finite tree and a bag for each of its nodes, such that the nodes
whose bags contain a given vertex induce a nonempty connected subtree, and the ends of every edge
lie in a common bag. (`Connected` includes nonempty.) -/
structure TreeDecomposition {V : Type} (G : SimpleGraph V) where
  Node : Type
  finite : Finite Node
  tree : SimpleGraph Node
  isTree : tree.IsTree
  bag : Node → Finset V
  connected : ∀ v, (tree.induce {t | v ∈ bag t}).Connected
  edge : ∀ v w, G.Adj v w → ∃ t, v ∈ bag t ∧ w ∈ bag t

/-- The treewidth: the least `k` such that `G` has a tree decomposition with at most `k + 1`
vertices in every bag. -/
noncomputable def treewidth {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : TreeDecomposition G, ∀ t, (T.bag t).card ≤ k + 1}

/-- `G` has a path decomposition with at most `k + 1` vertices in every bag: a finite sequence of
bags such that every vertex and every edge lies in some bag, and the bags that contain a given vertex
are consecutive. -/
def PathwidthLE {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Finset V), (∀ v, ∃ i, v ∈ X i) ∧
    (∀ v w, G.Adj v w → ∃ i, v ∈ X i ∧ w ∈ X i) ∧
    (∀ v (i j l : Fin m), i ≤ j → j ≤ l → v ∈ X i → v ∈ X l → v ∈ X j) ∧
    ∀ i, (X i).card ≤ k + 1

/-- The pathwidth: the least width of a path decomposition. -/
noncomputable def pathwidth {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | PathwidthLE G k}

/-- Every vertex of the subgraph `H` has at most `Δ` neighbours in `H`. -/
def MaxDegreeLE {V : Type} {G : SimpleGraph V} (H : G.Subgraph) (Δ : ℕ) : Prop :=
  ∀ v, (H.neighborSet v).ncard ≤ Δ

/-- The question for treewidth: one constant `c` such that every finite graph `G` has a subgraph `H`
of maximum degree at most `Δ` with `tw(G) ≤ c · tw(H)`. -/
def TreewidthQuestion (Δ : ℕ) : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
    ∃ H : G.Subgraph, MaxDegreeLE H Δ ∧ (treewidth G : ℝ) ≤ c * treewidth H.coe

/-- The question for pathwidth. -/
def PathwidthQuestion (Δ : ℕ) : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
    ∃ H : G.Subgraph, MaxDegreeLE H Δ ∧ (pathwidth G : ℝ) ≤ c * pathwidth H.coe

/-- How much is lost: there are finite graphs `G` of arbitrarily large treewidth `k` such that every
subgraph of maximum degree at most `Δ` has pathwidth at most `192 Δ k / √(log₂ k)`. -/
def Loss (Δ : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V), N ≤ treewidth G ∧
    ∀ H : G.Subgraph, MaxDegreeLE H Δ →
      (pathwidth H.coe : ℝ) * √(Real.logb 2 (treewidth G)) ≤ 192 * Δ * treewidth G

end SubcubicTreewidth

open SubcubicTreewidth in
/-- The answer is no for both widths and for every bound on the degrees, `Δ = 3` included. -/
def Claim : Prop :=
  ∀ Δ : ℕ, ¬ TreewidthQuestion Δ ∧ ¬ PathwidthQuestion Δ ∧ Loss Δ
