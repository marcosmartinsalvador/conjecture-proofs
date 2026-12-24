import conjectures.polyhedra_simple_grid.Statement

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

/-- every set of corners of the tetrahedron is a face -/
theorem tetra_face (S : Finset (Fin 4)) : IsFace tetra S := by
  classical
  let c : ℝ := if 0 ∈ S then 0 else 1
  have e : ∀ (u : Fin 3 → ℝ) (k : Fin 3), u ⬝ᵥ tetra k.succ = u k := fun u k => by fin_cases k <;> simp [tetra]
  refine ⟨fun k => if k.succ ∈ S then c else c - 1, c, fun i hi => ?_, fun i hi => ?_⟩
  · induction i using Fin.cases with
    | zero => simp [tetra, c, hi]
    | succ k => rw [e]; simp [hi]
  · induction i using Fin.cases with
    | zero => simp [tetra, c, hi]
    | succ k => rw [e]; simp [hi]

theorem tetra_side (S : Finset (Fin 4)) : IsSide tetra S ↔ S.card = 3 := by
  have key : ∀ S : Finset (Fin 4), S ≠ Finset.univ → ∃ T : Finset (Fin 4), T.card = 3 ∧ S ⊆ T := by decide
  constructor
  · intro h
    obtain ⟨T, hT, hST⟩ := key S h.prop.2
    have := h.le_of_ge ⟨tetra_face T, fun h => by rw [h] at hT; simp at hT⟩ hST
    rw [← hT, Finset.Subset.antisymm hST this]
  · intro h
    refine ⟨⟨tetra_face S, fun h' => by rw [h'] at h; simp at h⟩, fun T hT hST => ?_⟩
    have h1 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hT.2)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact (Finset.eq_of_subset_of_card_le hST (by omega)).ge

/-- The definition is not empty: a tetrahedron is a polyhedron with exactly three sides at each corner. -/
theorem tetra_ok : IsSimplePolyhedron tetra where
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
  corner := fun i => tetra_face {i}
  three := fun i => by
    have e : {S | IsSide tetra S ∧ i ∈ S} = ((Finset.univ.filter fun S : Finset (Fin 4) => S.card = 3 ∧ i ∈ S : Finset _) : Set _) := by
      ext S; simp [tetra_side]
    rw [e, Set.ncard_coe_finset]
    clear e; revert i; decide

/-- The corners of a pyramid over a square; the top is `0`. -/
def pyramid : Fin 5 → Fin 3 → ℝ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]]

/-- The definition does ask for three sides at each corner: a pyramid over a square, with four sides at the top, is not allowed. -/
theorem pyramid_not : ¬ IsSimplePolyhedron pyramid := by
  intro H
  have dot : ∀ u : Fin 3 → ℝ, u ⬝ᵥ pyramid 0 = u 2 ∧ u ⬝ᵥ pyramid 1 = u 0 ∧ u ⬝ᵥ pyramid 2 = u 1 ∧ u ⬝ᵥ pyramid 3 = -u 0 ∧ u ⬝ᵥ pyramid 4 = -u 1 := fun u => by
    simp [pyramid, dotProduct, Fin.sum_univ_three]
  have face : ∀ a b : ℝ, ∀ S : Finset (Fin 5), 0 ∈ S → (1 ∈ S → a = 1) → (1 ∉ S → a < 1) → (2 ∈ S → b = 1) → (2 ∉ S → b < 1) →
      (3 ∈ S → a = -1) → (3 ∉ S → -1 < a) → (4 ∈ S → b = -1) → (4 ∉ S → -1 < b) → IsFace pyramid S := by
    intro a b S h0 h1 h1' h2 h2' h3 h3' h4 h4'
    obtain ⟨d0, d1, d2, d3, d4⟩ := dot ![a, b, 1]
    refine ⟨![a, b, 1], 1, fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact d0
      · exact d1.trans (h1 hi)
      · exact d2.trans (h2 hi)
      · exact d3.trans (by have := h3 hi; simp [this])
      · exact d4.trans (by have := h4 hi; simp [this])
    · fin_cases i
      · exact absurd h0 hi
      · exact d1.trans_lt (h1' hi)
      · exact d2.trans_lt (h2' hi)
      · exact d3.trans_lt (by have := h3' hi; simp; linarith)
      · exact d4.trans_lt (by have := h4' hi; simp; linarith)
  have big : ∀ S : Finset (Fin 5), IsFace pyramid S → 0 ∈ S → ((1 ∈ S ∧ 3 ∈ S) ∧ (2 ∈ S ∨ 4 ∈ S) ∨ (2 ∈ S ∧ 4 ∈ S) ∧ (1 ∈ S ∨ 3 ∈ S)) → S = Finset.univ := by
    rintro S ⟨u, c, h1, h2⟩ h0 h
    obtain ⟨d0, d1, d2, d3, d4⟩ := dot u
    have z0 := h1 0 h0; rw [d0] at z0
    have a1 := h1 1; have a2 := h1 2; have a3 := h1 3; have a4 := h1 4
    have b1 := h2 1; have b2 := h2 2; have b3 := h2 3; have b4 := h2 4
    rw [d1] at a1 b1; rw [d2] at a2 b2; rw [d3] at a3 b3; rw [d4] at a4 b4
    have hc : c = 0 ∧ u 0 = 0 ∧ u 1 = 0 := by
      rcases h with ⟨⟨h, h'⟩, h'' | h''⟩ | ⟨⟨h, h'⟩, h'' | h''⟩
      · have := a1 h; have := a3 h'; have := a2 h''; exact ⟨by linarith, by linarith, by linarith⟩
      · have := a1 h; have := a3 h'; have := a4 h''; exact ⟨by linarith, by linarith, by linarith⟩
      · have := a2 h; have := a4 h'; have := a1 h''; exact ⟨by linarith, by linarith, by linarith⟩
      · have := a2 h; have := a4 h'; have := a3 h''; exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨hc, hu0, hu1⟩ := hc
    refine Finset.eq_univ_iff_forall.2 fun i => ?_
    by_contra hi
    fin_cases i
    · exact hi h0
    · have := b1 hi; linarith
    · have := b2 hi; linarith
    · have := b3 hi; linarith
    · have := b4 hi; linarith
  have side : ∀ S ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 1, 4}} : Finset (Finset (Fin 5))), IsSide pyramid S ∧ 0 ∈ S := by
    intro S hS
    have hf : IsFace pyramid S ∧ S ≠ Finset.univ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · exact ⟨face 1 1 _ (by decide) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num) (by simp) (by norm_num), by decide⟩
      · exact ⟨face (-1) 1 _ (by decide) (by simp) (by norm_num) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num), by decide⟩
      · exact ⟨face (-1) (-1) _ (by decide) (by simp) (by norm_num) (by simp) (by norm_num) (by simp) (by simp) (by simp) (by simp), by decide⟩
      · exact ⟨face 1 (-1) _ (by decide) (by simp) (by simp) (by simp) (by norm_num) (by simp) (by norm_num) (by simp) (by simp), by decide⟩
    have comb : ∀ S ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 1, 4}} : Finset (Finset (Fin 5))), 0 ∈ S ∧ ∀ T : Finset (Fin 5), S ⊆ T → ¬ T ⊆ S →
        0 ∈ T ∧ ((1 ∈ T ∧ 3 ∈ T) ∧ (2 ∈ T ∨ 4 ∈ T) ∨ (2 ∈ T ∧ 4 ∈ T) ∧ (1 ∈ T ∨ 3 ∈ T)) := by decide +kernel
    refine ⟨⟨hf, fun T hT hST => ?_⟩, (comb S hS).1⟩
    by_contra hcon
    obtain ⟨t0, t⟩ := (comb S hS).2 T hST hcon
    exact hT.2 (big T hT.1 t0 t)
  have h3 := H.three 0
  have hsub : ((({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 1, 4}} : Finset (Finset (Fin 5))) : Finset _) : Set (Finset (Fin 5))) ⊆ {S | IsSide pyramid S ∧ 0 ∈ S} :=
    fun S hS => side S (Finset.mem_coe.1 hS)
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h3, Set.ncard_coe_finset] at this
  exact absurd this (by decide)

end PolyhedraGrid
