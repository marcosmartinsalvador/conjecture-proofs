import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Geometry.Convex.Cone.Pointed

/-! Nicolas Monod, *Fixed points in convex cones*, Trans. Amer. Math. Soc. Ser. B 4 (2017), 68-93.

"Problem 43. Find a finitely generated group of exponential growth enjoying the fixed-point property
for cones." "Problem 44. Exhibit two groups with the fixed-point property for cones such that their
product does not have this property."

There are none: the property is the same as subexponential growth. -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

/-- "A group `G` is called subexponential if `lim |S^n|^(1/n) = 1` for every finite subset `S ⊆ G`,
where `S^n` is the set of `n`-fold products of elements of `S`" (Section 8; for nonempty `S`). -/
def Subexponential (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, S.Nonempty →
    Tendsto (fun n : ℕ => ((((S : Set G) ^ n).ncard : ℕ) : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1)

section Cone

variable {G : Type*} [Group G] {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A representation of `G` on the cone `C ⊆ E`: an action by continuous linear maps of `E` that
preserve the order given by `C`. -/
def PreservesCone (ρ : G →* (E →L[ℝ] E)) (C : PointedCone ℝ E) : Prop :=
  ∀ g, ∀ x ∈ C, ρ g x ∈ C

/-- The cone is proper: `C ∩ (-C) = {0}`. -/
def Proper (C : PointedCone ℝ E) : Prop := ∀ x ∈ C, -x ∈ C → x = 0

/-- The cone is weakly complete: complete for the weak topology of `E`. -/
def WeaklyComplete [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (C : PointedCone ℝ E) : Prop :=
  letI := IsTopologicalAddGroup.rightUniformSpace (WeakSpace ℝ E)
  IsComplete (toWeakSpace ℝ E '' (C : Set E))

/-- Definition 1: of locally bounded type, "if there exists an element `x ≠ 0` in `C` whose orbit is
bounded". -/
def LocallyBoundedType (ρ : G →* (E →L[ℝ] E)) (C : PointedCone ℝ E) : Prop :=
  ∃ x ∈ C, x ≠ 0 ∧ Bornology.IsVonNBounded ℝ (Set.range fun g => ρ g x)

/-- Definition 2: of cobounded type, "if there exists a continuous linear form `φ ∈ E'` which
`G`-dominates all other `l ∈ E'`", that is, there are `g₁, …, gₙ ∈ G` with `± l ≤ ∑ gᵢ φ`, in the
order and with the action that the dual `E'` has from `C` and `ρ`. -/
def CoboundedType (ρ : G →* (E →L[ℝ] E)) (C : PointedCone ℝ E) : Prop :=
  ∃ φ : E →L[ℝ] ℝ, ∀ l : E →L[ℝ] ℝ, ∃ (n : ℕ) (g : Fin n → G),
    ∀ x ∈ C, l x ≤ ∑ i, φ (ρ (g i)⁻¹ x) ∧ -l x ≤ ∑ i, φ (ρ (g i)⁻¹ x)

end Cone

universe u v

/-- Definition 4: "A group `G` has the fixed-point property for cones if every `G`-representation of
locally bounded cobounded type on any weakly complete proper convex cone has a non-zero fixed
point." The ambient spaces are locally convex and Hausdorff. -/
def FixedPointPropertyForCones (G : Type u) [Group G] : Prop :=
  ∀ (E : Type v) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (ρ : G →* (E →L[ℝ] E)) (C : PointedCone ℝ E),
    PreservesCone ρ C → Proper C → WeaklyComplete C → LocallyBoundedType ρ C → CoboundedType ρ C →
      ∃ x ∈ C, x ≠ 0 ∧ ∀ g, ρ g x = x

end ConeFixedPoint

open ConeFixedPoint in
/-- A group has the fixed-point property for cones exactly if it is subexponential (so no group of
exponential growth has it), and the product of two groups with the property has it. -/
def Claim : Prop :=
  (∀ (G : Type) [Group G], FixedPointPropertyForCones.{0, 0} G ↔ Subexponential G) ∧
  ∀ (G H : Type) [Group G] [Group H], FixedPointPropertyForCones.{0, 0} G →
    FixedPointPropertyForCones.{0, 0} H → FixedPointPropertyForCones.{0, 0} (G × H)
