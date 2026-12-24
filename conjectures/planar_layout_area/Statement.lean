import Mathlib

/-!
# Planar networks in area O(n log n)

S. N. Bhatt and F. T. Leighton, *A framework for solving VLSI graph layout problems*, J. Comput. System Sci. 28 (1984), 300-343, open problem 1: can every planar graph with `n` nodes of
degree at most 4 be laid out in area `O(n log n)`? (Known: `O(n log² n)`; Leighton's tree of meshes needs `n log n`.)

The model is Thompson's grid model: nodes are grid points, wires run along grid lines, two wires never run along the same piece of grid line, and where two wires meet they cross.
-/

namespace PlanarLayout

open SimpleGraph

/-- `G` is planar: around every node the outgoing edges (darts) can be put in a cyclic order `σ` such that Euler's formula `V - E + F = 2 C` holds. Here `V` is the number of nodes that have an edge
(orbits of `σ`), `E` the number of edges (orbits of the reversal of darts), `F` the number of faces (orbits of "reverse, then turn") and `C` the number of components with an edge (orbits of
both together). -/
def IsPlanar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ σ : Equiv.Perm G.Dart,
    (∀ d e : G.Dart, σ.SameCycle d e ↔ d.fst = e.fst) ∧
    let α : Equiv.Perm G.Dart := Function.Involutive.toPerm Dart.symm Dart.symm_involutive
    let orbits (H : Subgroup (Equiv.Perm G.Dart)) : ℕ := Nat.card (MulAction.orbitRel.Quotient H G.Dart)
    orbits (Subgroup.zpowers σ) + orbits (Subgroup.zpowers (σ * α)) =
      orbits (Subgroup.zpowers α) + 2 * orbits (Subgroup.closure {σ, α})

/-- Two grid points at distance one. -/
def GridStep (p q : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨ (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1))

/-- The wire `l` passes straight through its inner point `p`, horizontally or vertically. -/
def Straight (horizontal : Bool) (l : List (ℤ × ℤ)) (p : ℤ × ℤ) : Prop :=
  ∃ a b : ℤ × ℤ, ([a, p, b] <:+: l) ∧ if horizontal then a.2 = p.2 ∧ b.2 = p.2 else a.1 = p.1 ∧ b.1 = p.1

/-- A layout of `G` in the Thompson grid of width `W` and height `H`. -/
structure Layout {V : Type*} (G : SimpleGraph V) (W H : ℕ) where
  /-- the place of each node -/
  node : V → ℤ × ℤ
  /-- the wire of each edge, as the list of its grid points -/
  wire : Sym2 V → List (ℤ × ℤ)
  node_injective : Function.Injective node
  node_mem : ∀ v, 1 ≤ (node v).1 ∧ (node v).1 ≤ W ∧ 1 ≤ (node v).2 ∧ (node v).2 ≤ H
  wire_mem : ∀ e ∈ G.edgeSet, ∀ p ∈ wire e, 1 ≤ p.1 ∧ p.1 ≤ W ∧ 1 ≤ p.2 ∧ p.2 ≤ H
  /-- a wire is a path in the grid without repeated points that joins the two ends of its edge -/
  wire_chain : ∀ e ∈ G.edgeSet, (wire e).IsChain GridStep ∧ (wire e).Nodup
  wire_ends : ∀ e ∈ G.edgeSet, ∃ u v, e = s(u, v) ∧ (wire e).head? = some (node u) ∧ (wire e).getLast? = some (node v)
  /-- a wire meets no nodes except its two ends -/
  wire_node : ∀ e ∈ G.edgeSet, ∀ v, node v ∈ wire e → v ∈ e
  /-- where two wires meet, and it is not a common end, one passes straight horizontally and the other straight vertically -/
  wire_cross : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → ∀ p ∈ wire e, p ∈ wire f →
    (∃ v, v ∈ e ∧ v ∈ f ∧ p = node v) ∨
    ∃ b : Bool, Straight b (wire e) p ∧ Straight (!b) (wire f) p

end PlanarLayout

open PlanarLayout in
/-- There is a constant `K` such that every planar graph with `n ≥ 2` nodes, all of degree at most 4, has a layout of area at most `K n log₂ n`. -/
def Claim : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → IsPlanar G → (∀ v, G.degree v ≤ 4) →
    ∃ W H : ℕ, W * H ≤ K * (n * Nat.log 2 n) ∧ Nonempty (Layout G W H)
