import conjectures.dirac_motzkin_explicit.Proof

/-! Small facts that would fail if the definition in the statement were wrong. -/

namespace DME

/-- `ordinaryLines S` in plain words: the lines through two points of `S` and no third one. -/
theorem mem_ordinaryLines_iff (S : Set Pt) (L : AffineSubspace ℝ Pt) :
    L ∈ ordinaryLines S ↔ ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ L = line[ℝ, s, t] ∧
      ∀ v ∈ S, v ∈ L → v = s ∨ v = t := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, t, hst, he⟩ := Set.ncard_eq_two.mp h2
    have hs := he.ge (by simp : s ∈ ({s, t} : Set Pt))
    have ht := he.ge (by simp : t ∈ ({s, t} : Set Pt))
    refine ⟨s, hs.1, t, ht.1, hst, ?_, fun v hv hvL => he.le ⟨hv, hvL⟩⟩
    symm
    have hle : line[ℝ, s, t] ≤ L := by
      rw [affineSpan_le]
      rintro x (rfl | rfl)
      · exact hs.2
      · exact ht.2
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ⟨s, subset_affineSpan _ _ (by simp)⟩ hle
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    rw [h1, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hst)
  · rintro ⟨s, hs, t, ht, hst, rfl, h⟩
    refine ⟨?_, ?_⟩
    · rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hst)
    · have : S ∩ line[ℝ, s, t] = {s, t} := by
        ext x
        constructor
        · rintro ⟨hx, hx'⟩; exact h x hx hx'
        · rintro (rfl | rfl)
          · exact ⟨hs, left_mem_affineSpan_pair _ _ _⟩
          · exact ⟨ht, right_mem_affineSpan_pair _ _ _⟩
      rw [this]; exact Set.ncard_pair hst

/-- the middle of three points on a line: that line is not ordinary -/
theorem not_ordinary_of_third {S : Set Pt} {s t v : Pt} (hs : s ∈ S) (ht : t ∈ S) (hv : v ∈ S)
    (hst : s ≠ t) (h1 : v ≠ s) (h2 : v ≠ t) (h : v ∈ line[ℝ, s, t]) :
    line[ℝ, s, t] ∉ ordinaryLines S := by
  rintro ⟨-, h3⟩
  have h4 : ({s, t, v} : Set Pt) ⊆ S ∩ line[ℝ, s, t] := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨hs, left_mem_affineSpan_pair _ _ _⟩
    · exact ⟨ht, right_mem_affineSpan_pair _ _ _⟩
    · exact ⟨hv, h⟩
  have h5 := Set.ncard_le_ncard h4 (Set.finite_of_ncard_ne_zero (by omega))
  rw [h3, Set.ncard_eq_three.mpr ⟨s, t, v, hst, h1.symm, h2.symm, rfl⟩] at h5
  omega

end DME
