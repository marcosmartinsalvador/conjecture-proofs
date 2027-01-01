import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Almost disjoint triangles in space

**Source.** G. Károlyi and J. Solymosi, *Almost disjoint triangles in 3-space*, Discrete Comput.
Geom. 28 (2002), 577-583, after a question of G. Kalai (1995), posed again by G. M. Ziegler. Two
triangles in `ℝ³` are *almost disjoint* if they are disjoint or meet at a single common vertex. What
is the largest number `T(n)` of pairwise almost disjoint triangles spanned by `n` points?
I. Pak (Hexagon 2612.06757, 23 December 2026) proved `T(n) ≥ ⌊(n² + 3)/12⌋` and asks: what is the
optimal constant `c` in the upper bound `T(n) ≤ (c + o(1)) n²`?

**What is stated here:** `n(n - 3)/6 ≤ T(n) ≤ n(n - 1)/6` for every `n`. So the optimal constant is
`1/6`. (The upper bound is the well-known count of pairs.)
-/

namespace AlmostDisjoint

/-- Points of space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Three points that do not lie on a line. -/
def IsTriangle (t : Finset Space) : Prop :=
  t.card = 3 ∧ AffineIndependent ℝ ((↑) : t → Space)

/-- The two triangles are disjoint or meet at a single common vertex. -/
def AlmostDisjointPair (s t : Finset Space) : Prop :=
  convexHull ℝ (s : Set Space) ∩ convexHull ℝ (t : Set Space) = ∅ ∨
    ∃ v ∈ s, v ∈ t ∧ convexHull ℝ (s : Set Space) ∩ convexHull ℝ (t : Set Space) = {v}

/-- `F` is a family of pairwise almost disjoint triangles with all corners in `V`. -/
def IsFamily (V : Finset Space) (F : Finset (Finset Space)) : Prop :=
  (∀ t ∈ F, t ⊆ V ∧ IsTriangle t) ∧ ∀ s ∈ F, ∀ t ∈ F, s ≠ t → AlmostDisjointPair s t

end AlmostDisjoint

open AlmostDisjoint in
/-- On some `n` points there are at least `n(n - 3)/6` pairwise almost disjoint triangles, and on no
`n` points are there more than `n(n - 1)/6`. -/
def Claim : Prop :=
  ∀ n : ℕ,
    (∃ V F, V.card = n ∧ IsFamily V F ∧ n * (n - 3) ≤ 6 * F.card) ∧
    ∀ V F, V.card = n → IsFamily V F → 6 * F.card ≤ n * (n - 1)
