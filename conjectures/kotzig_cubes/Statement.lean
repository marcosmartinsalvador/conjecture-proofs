import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.InformationTheory.Hamming

/-- The `d`-dimensional cube: its vertices are the words of `d` bits, and two words are
adjacent when they differ in exactly one place. -/
def cube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The edges of the complete graph on `n` vertices can be split into copies of the `d`-cube:
there is a set `C` of subgraphs of it, each isomorphic to the `d`-cube, such that every edge
lies in exactly one of them. -/
def CubesSplit (d n : ℕ) : Prop :=
  ∃ C : Set (⊤ : SimpleGraph (Fin n)).Subgraph,
    (∀ H ∈ C, Nonempty (H.coe ≃g cube d)) ∧
    ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, ∃! H, H ∈ C ∧ e ∈ H.edgeSet

/-- **Kotzig's problem on cubes (1979).** For `d ≥ 1` and `n ≥ 2`, the edges of the complete
graph on `n` vertices can be split into copies of the `d`-cube exactly when there are enough
vertices for one cube, the number `d` divides the degree `n - 1`, and the number `d * 2 ^ (d - 1)`
of edges of a cube divides the number `n * (n - 1) / 2` of edges (written without halves). -/
def Claim : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 2 ≤ n →
    (CubesSplit d n ↔ 2 ^ d ≤ n ∧ d ∣ n - 1 ∧ d * 2 ^ d ∣ n * (n - 1))
