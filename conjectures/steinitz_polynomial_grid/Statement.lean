import Mathlib

/-!
# Triangulated polyhedra fit on a polynomial grid

I. Pak and S. Wilson, *A quantitative Steinitz theorem for plane triangulations* (arXiv:1311.0558,
JCTB 127, 2017), section 6.1: "we conjecture that for triangulations a polynomial size grid is
sufficient indeed". (Ziegler, *Lectures on Polytopes*, Problem 4.16, asks it for all polyhedra.)

The claim: there is a constant `C` such that every convex polyhedron with `n` corners, all of whose
faces are triangles, can be redrawn with exactly the same faces and with whole-number corners
between `0` and `n ^ C`.
-/

namespace PolyhedraGrid

/-- `S` is the set of corners on a face of the convex polyhedron with corners `p i`: some linear
function is equal to `c` at the corners in `S` and smaller than `c` at all other corners.
(As usual, the empty set and the whole polyhedron count as faces.) -/
def IsFace {n : ℕ} (p : Fin n → Fin 3 → ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ (u : Fin 3 → ℝ) (c : ℝ), (∀ i ∈ S, u ⬝ᵥ p i = c) ∧ ∀ i ∉ S, u ⬝ᵥ p i < c

/-- The points `p i` are the `n` corners of a convex polyhedron in space, not contained in a plane,
and all its faces are triangles: each `p i` is a corner, and a face other than the whole polyhedron
has at most three corners. -/
structure IsTriangulatedPolyhedron {n : ℕ} (p : Fin n → Fin 3 → ℝ) : Prop where
  solid : affineSpan ℝ (Set.range p) = ⊤
  corner : ∀ i, IsFace p {i}
  triangle : ∀ S, IsFace p S → S ≠ Finset.univ → S.card ≤ 3

end PolyhedraGrid

open PolyhedraGrid in
/-- There is a constant `C` such that for every convex polyhedron with `n` corners and only
triangular faces there is another one, with whole-number coordinates between `0` and `n ^ C`, in
which the same sets of corners form faces. -/
def Claim : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ), IsTriangulatedPolyhedron p →
    ∃ q : Fin n → Fin 3 → ℤ, (∀ i k, 0 ≤ q i k ∧ q i k ≤ (n : ℤ) ^ C) ∧
      IsTriangulatedPolyhedron (fun i k => (q i k : ℝ)) ∧
      ∀ S, IsFace p S ↔ IsFace (fun i k => (q i k : ℝ)) S
