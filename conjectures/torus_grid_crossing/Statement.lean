import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.UnitInterval

/-!
# The crossing number of the product of two cycles

**Source.** F. Harary, P. C. Kainen and A. J. Schwenk, *Toroidal graphs with arbitrarily high
crossing numbers*, Nanta Math. 6 (1973), 58-67, conjectured that the crossing number of the
Cartesian product of two cycles is `cr (C_m □ C_n) = (m - 2) n` for all `3 ≤ m ≤ n`.

**What is stated here** is that conjecture, for all `3 ≤ m ≤ n`. The definitions below, and the
form of the claim, are those of the statement "harary_kainen_schwenk" in the file
`HararyKainenCrossingNumber.lean` proposed for google-deepmind/formal-conjectures (pull request
11577, 23 December 2026, Apache License 2.0): a drawing in the plane has injective continuous
curves as edges, no edge runs through a vertex, two edges meet in their interiors only in
finitely many points, all of them transversal crossings, and no three edges meet in one point.
The crossing number is the least number of crossing points of such a drawing.
-/

namespace TorusGridCrossing

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A drawing of `G` in the plane. Distinct vertices occupy distinct points. Each edge is an
injective continuous curve between its endpoints, and the interior of the curve meets no vertex. -/
structure Drawing (G : SimpleGraph V) where
  pos : V → ℝ × ℝ
  pos_injective : Function.Injective pos
  curve : G.edgeSet → unitInterval → ℝ × ℝ
  curve_continuous : ∀ e, Continuous (curve e)
  curve_injective : ∀ e, Function.Injective (curve e)
  curve_ends : ∀ e : G.edgeSet, s(curve e 0, curve e 1) = e.1.map pos
  interior_avoids_vertices : ∀ e, ∀ t ∈ Set.Ioo (0 : unitInterval) 1, ∀ v, curve e t ≠ pos v

/-- The drawn edge without its endpoints. -/
def edgeInterior (D : Drawing G) (e : G.edgeSet) : Set (ℝ × ℝ) :=
  D.curve e '' Set.Ioo (0 : unitInterval) 1

/-- Two sets cross transversally at `point` when a chart around the point carries them to the
two coordinate axes. -/
def ProperCrossing (first second : Set (ℝ × ℝ)) (point : ℝ × ℝ) : Prop :=
  ∃ chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
    point ∈ chart.source ∧ chart point = (0, 0) ∧
    chart '' (chart.source ∩ first) = chart.target ∩ {image | image.2 = 0} ∧
    chart '' (chart.source ∩ second) = chart.target ∩ {image | image.1 = 0}

/-- The points at which two distinct edges meet in their interiors. -/
def crossingPoints (D : Drawing G) : Set (ℝ × ℝ) :=
  {point | ∃ e f : G.edgeSet, e ≠ f ∧ point ∈ edgeInterior D e ∧ point ∈ edgeInterior D f}

/-- A drawing with finitely many crossing points, each a transversal crossing of exactly two
edges. -/
structure AdmissibleDrawing (G : SimpleGraph V) extends Drawing G where
  crossings_finite : (crossingPoints toDrawing).Finite
  crossings_proper : ∀ e f : G.edgeSet, e ≠ f → ∀ point,
    point ∈ edgeInterior toDrawing e → point ∈ edgeInterior toDrawing f →
    ProperCrossing (edgeInterior toDrawing e) (edgeInterior toDrawing f) point
  no_triples : ∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
    edgeInterior toDrawing e ∩ edgeInterior toDrawing f ∩ edgeInterior toDrawing g = ∅

/-- The number of crossing points of an admissible drawing. -/
noncomputable def crossingCount (D : AdmissibleDrawing G) : ℕ :=
  D.crossings_finite.toFinset.card

end TorusGridCrossing

open SimpleGraph in
/-- **Claim** (Harary, Kainen, Schwenk 1973). For all `3 ≤ m ≤ n`, the least number of crossings
in a drawing of the Cartesian product of the cycles `C_m` and `C_n` in the plane is `(m - 2) n`:
some admissible drawing has exactly that many crossing points, and none has fewer. -/
def Claim : Prop :=
  ∀ m n : ℕ, 3 ≤ m → m ≤ n →
    IsLeast (Set.range
      (TorusGridCrossing.crossingCount (G := cycleGraph m □ cycleGraph n))) ((m - 2) * n)
