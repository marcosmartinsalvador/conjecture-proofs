import conjectures.polyhedra_simple_grid.Statement

/-! The polyhedra of the earlier theorem (`conjectures/steinitz_polynomial_grid`): only triangular faces. -/

namespace PolyhedraGrid

/-- The points `p i` are the `n` corners of a convex polyhedron in space, not contained in a plane,
and all its faces are triangles: each `p i` is a corner, and a face other than the whole polyhedron
has at most three corners. -/
structure IsTriangulatedPolyhedron {n : ℕ} (p : Fin n → Fin 3 → ℝ) : Prop where
  solid : affineSpan ℝ (Set.range p) = ⊤
  corner : ∀ i, IsFace p {i}
  triangle : ∀ S, IsFace p S → S ≠ Finset.univ → S.card ≤ 3

end PolyhedraGrid
