import Mathlib

/-!
Angles in straight-line drawings (Formann, Hagerup, Haralambides, Kaufmann, Leighton, Symvonis,
Welzl, Woeginger 1990). They drew every graph of maximum degree `d` in the plane, with straight
edges, so that any two edges at a common vertex form an angle of at least a constant times `1 / d²`,
and asked for the best bound. Some graphs of maximum degree `d` allow no more than a constant times
`log d / d²`.

The claim: `log d / d²` is always reached. There is one constant `c > 0` such that every finite graph
of maximum degree at most `d` has a drawing with different points for different vertices, no three
of them on a line, and an angle of at least `c * log d / d²` between any two edges at a vertex.
-/

open scoped EuclideanGeometry

/-- Every graph of maximum degree at most `d` has a straight-line drawing in the plane with all
angles between edges at a common vertex at least `c * log d / d²`. -/
def Claim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ d) →
    ∃ p : V → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
      (∀ u v w, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ {p u, p v, p w}) ∧
      ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w →
        c * Real.log d / d ^ 2 ≤ ∠ (p u) (p v) (p w)
