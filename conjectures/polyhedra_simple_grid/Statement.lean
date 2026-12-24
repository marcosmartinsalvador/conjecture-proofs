import Mathlib

/-!
# Polyhedra with three faces at each corner fit on a polynomial grid

G. M. Ziegler, *Lectures on Polytopes* (1995), Problem 4.16: can every convex polyhedron with `n` corners be redrawn
with whole-number corners whose size is bounded by a power of `n`? This is the case in which exactly three faces meet at
each corner (simple polyhedra). I. Pak, *Hexagon* 2612.06450, 8.1 (23 December 2026) lists it as open.

The claim: there is a constant `C` such that every convex polyhedron with `n` corners and exactly three faces at each
corner can be redrawn with exactly the same faces and with whole-number corners between `0` and `n ^ C`.
-/

namespace PolyhedraGrid

/-- `S` is the set of corners on a face of the convex polyhedron with corners `p i`: some linear
function is equal to `c` at the corners in `S` and smaller than `c` at all other corners.
(As usual, the empty set, the corners, the edges and the whole polyhedron count as faces.) -/
def IsFace {n : ℕ} (p : Fin n → Fin 3 → ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ (u : Fin 3 → ℝ) (c : ℝ), (∀ i ∈ S, u ⬝ᵥ p i = c) ∧ ∀ i ∉ S, u ⬝ᵥ p i < c

/-- `S` is the set of corners on one of the sides (two-dimensional faces, facets) of the polyhedron: a
largest face other than the whole polyhedron. -/
def IsSide {n : ℕ} (p : Fin n → Fin 3 → ℝ) (S : Finset (Fin n)) : Prop :=
  Maximal (fun S => IsFace p S ∧ S ≠ Finset.univ) S

/-- The points `p i` are the `n` corners of a convex polyhedron in space, not contained in a plane,
and exactly three sides meet at each corner. -/
structure IsSimplePolyhedron {n : ℕ} (p : Fin n → Fin 3 → ℝ) : Prop where
  solid : affineSpan ℝ (Set.range p) = ⊤
  corner : ∀ i, IsFace p {i}
  three : ∀ i, {S | IsSide p S ∧ i ∈ S}.ncard = 3

end PolyhedraGrid

open PolyhedraGrid in
/-- There is a constant `C` such that for every convex polyhedron with `n` corners and exactly three
sides at each corner there is another one, with whole-number coordinates between `0` and `n ^ C`, in
which the same sets of corners form faces. -/
def Claim : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ), IsSimplePolyhedron p →
    ∃ q : Fin n → Fin 3 → ℤ, (∀ i k, 0 ≤ q i k ∧ q i k ≤ (n : ℤ) ^ C) ∧
      IsSimplePolyhedron (fun i k => (q i k : ℝ)) ∧
      ∀ S, IsFace p S ↔ IsFace (fun i k => (q i k : ℝ)) S
