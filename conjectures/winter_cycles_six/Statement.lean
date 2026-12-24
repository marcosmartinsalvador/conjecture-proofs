import Mathlib

/-!
# Winter's two-cycle statement for three to six common vertices

M. Winter (Master's thesis, TU Chemnitz 2016, Conjecture 3.1) conjectured: if two edge-disjoint
cycles of length `k + 1` share `s ≥ 2` vertices, then their union contains two different paths of
length `k` with the same two ends. He proved it for `s = 2, 3, 4, k, k + 1`, and attributes
`s = 5, 6` to Kotzig (1983). This file states it for `3 ≤ s ≤ 6`. Together with Bondy's theorem
(two `(k+1)`-cycles of a graph in which any two vertices are joined by exactly one path of length
`k` share at least 3 vertices) it gives Kotzig's claim of 1983: such cycles share at least 7
vertices. The paths below are found inside `C ∪ D`, but the statement only asks for them in `G`.
-/

/-- Two cycles `C`, `D` of length `k + 1` in a simple graph `G`, with no common edge and with
between 3 and 6 common vertices, give two different paths of length `k` in `G` with the same ends. -/
def Claim : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (k : ℕ) (a b : V) (C : G.Walk a a) (D : G.Walk b b),
    C.IsCycle → D.IsCycle → C.length = k + 1 → D.length = k + 1 →
    (∀ e ∈ C.edges, e ∉ D.edges) →
    3 ≤ {v | v ∈ C.support ∧ v ∈ D.support}.ncard →
    {v | v ∈ C.support ∧ v ∈ D.support}.ncard ≤ 6 →
    ∃ (u v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ p.length = k ∧ q.length = k ∧ p ≠ q
