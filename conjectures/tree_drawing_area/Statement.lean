import Mathlib

/-!
# Every tree can be drawn in linear area

T. M. Chan, *Tree Drawings Revisited* (arXiv:1803.07185), page 2: the worst-case area needed to draw
arbitrary trees, planar and straight-line on the integer grid, "is surprisingly still open".
The claim: a constant times the number of vertices is always enough.
-/

namespace TreeDrawingArea

/-- A grid point as a point of the real plane. -/
def toPlane (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- `f` is a planar straight-line drawing of `G` on the `W × H` grid: distinct vertices go to distinct
grid points, and two different edges, drawn as straight segments, meet at most in the image of a
vertex that belongs to both of them. -/
structure IsPlanarGridDrawing {V : Type*} (G : SimpleGraph V) (W H : ℕ) (f : V → ℤ × ℤ) : Prop where
  injective : Function.Injective f
  inGrid : ∀ v, 1 ≤ (f v).1 ∧ (f v).1 ≤ W ∧ 1 ≤ (f v).2 ∧ (f v).2 ≤ H
  planar : ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    ∀ z ∈ segment ℝ (toPlane (f u)) (toPlane (f v)) ∩ segment ℝ (toPlane (f x)) (toPlane (f y)),
      ∃ w, w ∈ s(u, v) ∧ w ∈ s(x, y) ∧ z = toPlane (f w)

end TreeDrawingArea

open TreeDrawingArea in
/-- There is a constant `C` such that every tree on `n` vertices has a planar straight-line drawing
on an integer grid of area at most `C * n`. -/
def Claim : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree →
    ∃ (W H : ℕ) (f : Fin n → ℤ × ℤ), W * H ≤ C * n ∧ IsPlanarGridDrawing G W H f
