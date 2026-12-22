import conjectures.steinitz_polynomial_grid.Statement

/-! Small facts that would fail if a definition in `Statement.lean` were wrong. Not used in the proof. -/

namespace PolyhedraGrid

/-- `IsFace` is Mathlib's notion: `S` is a face exactly if it is the set of corners lying in some exposed
face (`IsExposed`) of the convex hull of the corners. -/
theorem isFace_iff_isExposed {n : ℕ} (p : Fin n → Fin 3 → ℝ) (S : Finset (Fin n)) :
    IsFace p S ↔ ∃ F, IsExposed ℝ (convexHull ℝ (Set.range p)) F ∧ ∀ i, i ∈ S ↔ p i ∈ F := by
  have key : ∀ (l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), (∀ i, l (p i) ≤ c) →
      ∀ y ∈ convexHull ℝ (Set.range p), l y ≤ c := by
    intro l c h y hy
    have : convexHull ℝ (Set.range p) ⊆ {y | l y ≤ c} :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) (convex_halfSpace_le l.isLinear c)
    exact this hy
  constructor
  · rintro ⟨u, c, h1, h2⟩
    by_cases hS : S.Nonempty
    · obtain ⟨i0, hi0⟩ := hS
      let l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := 
        { toFun := fun x => u ⬝ᵥ x, map_add' := fun x y => dotProduct_add u x y,
          map_smul' := fun c x => dotProduct_smul c u x }
      have hl : ∀ x, l x = u ⬝ᵥ x := fun x => rfl
      have hle : ∀ i, l (p i) ≤ c := fun i => by
        by_cases hi : i ∈ S
        · exact (h1 i hi).le
        · exact (h2 i hi).le
      refine ⟨{x ∈ convexHull ℝ (Set.range p) | ∀ y ∈ convexHull ℝ (Set.range p), l y ≤ l x}, ?_, ?_⟩
      · intro _
        exact ⟨LinearMap.toContinuousLinearMap l, rfl⟩
      · intro i
        have hmem : p i ∈ convexHull ℝ (Set.range p) := subset_convexHull _ _ ⟨i, rfl⟩
        constructor
        · intro hi
          refine ⟨hmem, fun y hy => ?_⟩
          rw [hl (p i), h1 i hi]; exact key l c hle y hy
        · rintro ⟨_, h⟩
          by_contra hi
          have := h (p i0) (subset_convexHull _ _ ⟨i0, rfl⟩)
          rw [hl, hl, h1 i0 hi0] at this
          exact absurd (h2 i hi) (not_lt.2 this)
    · refine ⟨∅, isExposed_empty, fun i => ?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.1 hS]
  · rintro ⟨F, hF, hS⟩
    by_cases hne : S.Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      obtain ⟨l, rfl⟩ := hF ⟨_, (hS i0).1 hi0⟩
      refine ⟨fun k => l (Pi.single k 1), l (p i0), ?_, ?_⟩
      all_goals
        have hu : ∀ x : Fin 3 → ℝ, (fun k => l (Pi.single k 1)) ⬝ᵥ x = l x := by
          intro x
          conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have : Pi.single k (x k) = x k • (Pi.single k (1 : ℝ) : Fin 3 → ℝ) := by
            rw [← Pi.single_smul]; simp
          rw [this, map_smul, smul_eq_mul, mul_comm]
      · intro i hi
        rw [hu]
        exact le_antisymm (((hS i0).1 hi0).2 _ ((hS i).1 hi).1) (((hS i).1 hi).2 _ ((hS i0).1 hi0).1)
      · intro i hi
        rw [hu]
        have hmem : p i ∈ convexHull ℝ (Set.range p) := subset_convexHull _ _ ⟨i, rfl⟩
        refine lt_of_le_of_ne (((hS i0).1 hi0).2 _ hmem) fun h => hi ((hS i).2 ⟨hmem, fun y hy => ?_⟩)
        rw [h]; exact ((hS i0).1 hi0).2 y hy
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hne
      refine ⟨0, 1, by simp, by simp⟩

/-- The corners of a tetrahedron. -/
def tetra : Fin 4 → Fin 3 → ℝ := ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]

/-- The definition is not empty: a tetrahedron is a polyhedron with triangular faces. -/
theorem tetra_ok : IsTriangulatedPolyhedron tetra where
  solid := by
    have h0 : tetra 0 ∈ Set.range tetra := ⟨0, rfl⟩
    refine (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨tetra 0, subset_affineSpan ℝ _ h0⟩).1 ?_
    rw [direction_affineSpan, Submodule.eq_top_iff']
    intro t
    have hd : ∀ k : Fin 3, (Pi.single k 1 : Fin 3 → ℝ) ∈ vectorSpan ℝ (Set.range tetra) := by
      intro k
      have h : tetra k.succ -ᵥ tetra 0 ∈ vectorSpan ℝ (Set.range tetra) := vsub_mem_vectorSpan ℝ ⟨_, rfl⟩ h0
      have e : tetra k.succ -ᵥ tetra 0 = Pi.single k 1 := by fin_cases k <;> simp [tetra]
      rwa [e] at h
    have e : t = t 0 • Pi.single 0 1 + t 1 • Pi.single 1 1 + t 2 • Pi.single 2 1 := by
      funext k; fin_cases k <;> simp
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hd 0)) (Submodule.smul_mem _ _ (hd 1)))
      (Submodule.smul_mem _ _ (hd 2))
  corner := by
    intro i
    fin_cases i
    · exact ⟨![-1, -1, -1], 0, by intro j; fin_cases j <;> simp [tetra], by intro j; fin_cases j <;> simp [tetra]⟩
    · exact ⟨![1, 0, 0], 1, by intro j; fin_cases j <;> simp [tetra], by intro j; fin_cases j <;> simp [tetra]⟩
    · exact ⟨![0, 1, 0], 1, by intro j; fin_cases j <;> simp [tetra], by intro j; fin_cases j <;> simp [tetra]⟩
    · exact ⟨![0, 0, 1], 1, by intro j; fin_cases j <;> simp [tetra], by intro j; fin_cases j <;> simp [tetra]⟩
  triangle := by
    intro S _ hS
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
    simp only [Finset.card_univ, Fintype.card_fin] at this; omega

end PolyhedraGrid
