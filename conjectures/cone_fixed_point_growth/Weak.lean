import conjectures.cone_fixed_point_growth.Statement

/-! Weak completeness, in terms of the continuous linear forms. -/

namespace ConeFixedPoint

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The values of a point at all continuous linear forms. -/
noncomputable def vals : WeakSpace ℝ E →+ ((E →L[ℝ] ℝ) → ℝ) where
  toFun x l := l ((toWeakSpace ℝ E).symm x)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem vals_inducing : IsInducing (vals (E := E)) := ⟨rfl⟩

/-- The cone is weakly complete if and only if every filter on it along which all continuous linear
forms converge has a weak limit in the cone. -/
theorem weaklyComplete_iff [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (C : PointedCone ℝ E) :
    WeaklyComplete C ↔
    ∀ F : Filter E, F.NeBot → (C : Set E) ∈ F → (∀ l : E →L[ℝ] ℝ, ∃ a, Tendsto l F (𝓝 a)) →
      ∃ x ∈ C, ∀ l : E →L[ℝ] ℝ, Tendsto l F (𝓝 (l x)) := by
  let := IsTopologicalAddGroup.rightUniformSpace (WeakSpace ℝ E)
  have : IsUniformAddGroup (WeakSpace ℝ E) := isUniformAddGroup_of_addCommGroup
  have hv : IsUniformInducing (vals (E := E)) :=
    AddMonoidHom.isUniformInducing_of_isInducing vals_inducing
  have hnhds : ∀ (F : Filter E) (x : E), F.map (toWeakSpace ℝ E) ≤ 𝓝 (toWeakSpace ℝ E x) ↔
      ∀ l : E →L[ℝ] ℝ, Tendsto l F (𝓝 (l x)) := by
    intro F x
    rw [vals_inducing.nhds_eq_comap, ← map_le_iff_le_comap, map_map]
    exact tendsto_pi_nhds
  constructor
  · intro hC F hF hCF hl
    choose a ha using hl
    have h1 : Cauchy (F.map (toWeakSpace ℝ E)) := by
      rw [← hv.cauchy_map_iff, map_map]
      exact (cauchy_nhds (a := a)).mono (tendsto_pi_nhds.2 ha)
    obtain ⟨y, ⟨x, hx, rfl⟩, h2⟩ := hC _ h1 (le_principal_iff.2 (image_mem_map hCF))
    exact ⟨x, hx, (hnhds F x).1 h2⟩
  · intro h F hF hCF
    have e : F = (F.map (toWeakSpace ℝ E).symm).map (toWeakSpace ℝ E) := by
      rw [map_map]; exact map_id.symm
    have hne := hF.1
    obtain ⟨x, hx, h1⟩ := h (F.map (toWeakSpace ℝ E).symm) inferInstance (by
        rw [mem_map]
        refine mem_of_superset (le_principal_iff.1 hCF) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hx) (by
        intro l
        have h2 : UniformContinuous fun x => vals (E := E) x l :=
          (Pi.uniformContinuous_proj _ l).comp hv.uniformContinuous
        exact CompleteSpace.complete (hF.map h2))
    refine ⟨toWeakSpace ℝ E x, ⟨x, hx, rfl⟩, ?_⟩
    rw [e]
    exact (hnhds _ x).2 h1

end ConeFixedPoint
