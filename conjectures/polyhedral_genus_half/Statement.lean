import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

/-!
# The largest genus of a polyhedral surface with `n` vertices

**Source.** P. McMullen, C. Schulz and J. M. Wills, *Polyhedral 2-manifolds in E³ with unusually
large genus*, Israel J. Math. 46 (1983), 127-144; G. M. Ziegler, *Polyhedral surfaces of high
genus* (2004), arXiv math/0412093. How large can the genus of a closed surface in `ℝ³` be, if it is
made of `n` points, straight edges and flat triangles, without self-intersections? Every
triangulated surface has genus at most `(n - 3)(n - 4)/12`, by counting. From 1983 the best known
in `ℝ³` was about `(1/8) n log₂ n`, and Ziegler hoped "that someone will be able to show that this
is good, or even best possible, or to improve upon it". Since December 2026 it was about `n²/36`.

**What is stated here:** genus `6m(m - 1) + 1` is possible with `12m` vertices, for every `m ≥ 2`. With
`n = 12m` this is `n²/24 - n/2 + 1`, and the count above allows at most `(n - 3)(n - 4)/12`. So the
largest genus is at least about half of what counting allows.

A family of flat triangles without self-intersections is a `Geometry.SimplicialComplex` of
Mathlib: its corners are affinely independent and two faces meet only in a common face.
-/

namespace PolyhedralSurface

variable {α : Type*} [DecidableEq α]

/-- The graph formed by the edges of a family `F` of faces. -/
def edgeGraph (F : Set (Finset α)) : SimpleGraph α where
  Adj a b := a ≠ b ∧ {a, b} ∈ F
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The link of `v`: two points are joined when they form a triangle of `F` with `v`. -/
def linkGraph (F : Set (Finset α)) (v : α) : SimpleGraph α where
  Adj a b := ({v, a, b} : Finset α).card = 3 ∧ {v, a, b} ∈ F
  symm := ⟨fun a b h => by rw [Finset.pair_comm b a]; exact h⟩
  loopless := ⟨fun a h => by
    have := Finset.card_insert_le v ({a, a} : Finset α)
    simp only [Finset.pair_eq_singleton, Finset.card_singleton] at h this
    omega⟩

/-- `F` is a triangulated closed connected orientable surface: finitely many vertices, edges and
triangles, every edge in exactly two triangles, and the triangles around every vertex form a single
cycle. -/
structure IsClosedSurface (F : Set (Finset α)) : Prop where
  finite : F.Finite
  nonempty : F.Nonempty
  /-- every face lies in a triangle -/
  pure : ∀ s ∈ F, ∃ t ∈ F, s ⊆ t ∧ t.card = 3
  /-- every edge lies in exactly two triangles -/
  two_triangles : ∀ e ∈ F, e.card = 2 → {t ∈ F | t.card = 3 ∧ e ⊆ t}.ncard = 2
  /-- the link of every vertex is connected (so it is a cycle, by `two_triangles`) -/
  link_connected : ∀ v a b, (edgeGraph F).Adj v a → (edgeGraph F).Adj v b →
    (linkGraph F v).Reachable a b
  /-- the surface is connected -/
  connected : ∀ a b, {a} ∈ F → {b} ∈ F → (edgeGraph F).Reachable a b
  /-- the triangles can be directed so that two triangles never run through a common edge in the
  same direction -/
  orientable : ∃ O : α → α → α → Prop,
    (∀ a b c, ({a, b, c} : Finset α).card = 3 → {a, b, c} ∈ F → O a b c ∨ O a c b) ∧
    (∀ a b c, O a b c → O b c a) ∧ ∀ a b c d, O a b c → O a b d → c = d

/-- Vertices minus edges plus triangles. -/
noncomputable def eulerChar (F : Set (Finset α)) : ℤ :=
  {s ∈ F | s.card = 1}.ncard - {s ∈ F | s.card = 2}.ncard + {s ∈ F | s.card = 3}.ncard

/-- `F` is a triangulated closed surface with `n` vertices and genus `g`. -/
def HasGenus (F : Set (Finset α)) (n g : ℕ) : Prop :=
  IsClosedSurface F ∧ {s ∈ F | s.card = 1}.ncard = n ∧ eulerChar F = 2 - 2 * (g : ℤ)

end PolyhedralSurface

open Classical in
/-- For every `m ≥ 2` some closed surface made of flat triangles in `ℝ³`, without
self-intersections, has `12m` vertices and genus `6m(m - 1) + 1`. And no such surface with `n`
vertices has genus above `(n - 3)(n - 4)/12`. -/
def Claim : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
    PolyhedralSurface.HasGenus K.faces (12 * m) (6 * m * (m - 1) + 1)) ∧
  ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (n g : ℕ),
    PolyhedralSurface.HasGenus K.faces n g → 12 * (g : ℤ) ≤ (n - 3) * (n - 4)
