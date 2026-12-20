import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Data.Real.Basic

/-!
# Dense graphs with no octahedron and only small independent sets: density 1/36

Erdős problem 579 (Erdős, Hajnal, Sós and Szemerédi, 1983) asks whether a graph on `n`
vertices with no octahedron `K_{2,2,2}` and at least `δ n²` edges must have an independent
set of size linear in `n`. The answer is no. The first proof of that, a Lean proof with
`δ = 3/2048`, is due to a solver named "Jordan" (conjectures.io, result
e4934265-aa96-4bf5-a3c0-d01153dfcfaa, accepted on 3 October 2026).

This file does not claim that answer. It states a stronger number for the same kind of
family: `δ = 1/36`. The published upper limit is `1/8`.
-/

open SimpleGraph
open Classical

namespace Oct

/-- The octahedron `K_{2,2,2}`: six vertices in three classes of two, with an edge exactly
between vertices of different classes. The same definition as in
`FormalConjectures/ErdosProblems/579.lean`. -/
abbrev octahedron := completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

end Oct

/-- For every `ε > 0` and every `N` there is a graph on some `n ≥ N` vertices that contains
no octahedron (as a subgraph, not necessarily induced), has at least `n² / 36` edges, and
has no independent set of more than `ε n` vertices. -/
def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    Oct.octahedron.Free G ∧
    (n : ℝ) ^ 2 / 36 ≤ (G.edgeFinset.card : ℝ) ∧
    (G.indepNum : ℝ) ≤ ε * n
