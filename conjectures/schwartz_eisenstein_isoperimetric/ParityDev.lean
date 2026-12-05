import conjectures.schwartz_eisenstein_isoperimetric.Develop
import conjectures.schwartz_eisenstein_isoperimetric.ParityCount

/-!
# The folding map on vertices and the signed area of a face

For a developing map `D` with values lattice isometries (`develop_exists`), put
`devV D v = D (faceAround v 0) v`. Then `D f v = devV D v` for every face `f ∋ v` (going
round `v`, `D` changes by reflections in lines through `v`, `isDev_around`, `reflE_edgeA`,
`reflE_edgeB`), `devV` is `G_β`-invariant (`develop_equivariant`), and on each face
`triCr (devV D) f = triCr (D f) f = affSgn (D f)` (an isometry multiplies signed areas by its
orientation sign; `triCr id f = 1`). Crossing an edge, `affSgn (D f)` and the colour flip
together exactly at folds (`affSgn_mul_reflE`), so `affSgn (D f) * colSign (colour of f)`
is constant (`face_connected`).
-/

namespace Schwartz

/-- The folding map on lattice points. -/
def devV (D : FIdx → Equiv.Perm Pt) (v : Pt) : Pt := D (faceAround v 0) v

/-- The element carried by an edge at `v` fixes `v`. -/
theorem pdev_tauE_fix (β : Pt) (c : Cell β → Bool) (v : Pt) (i : Fin 6) :
    tauE β c (edgeAround v i) v = v := by
  by_cases h : foldE β c (edgeAround v i)
  · rw [develop_tauE_pos h]
    have hm := mem_edgeAround v i
    simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · have := reflE_edgeA (edgeAround v i)
      rw [← hm] at this
      exact this
    · have := reflE_edgeB (edgeAround v i)
      rw [← hm] at this
      exact this
  · rw [develop_tauE_neg h]
    rfl

theorem pdev_step {β : Pt} {c : Cell β → Bool} {D : FIdx → Equiv.Perm Pt} (hD : IsDev β c D)
    (v : Pt) (i : Fin 6) : D (faceAround v i) v = D (faceAround v (i - 1)) v := by
  rw [isDev_around hD v i, Equiv.Perm.mul_apply, pdev_tauE_fix]

theorem devV_face {β : Pt} {c : Cell β → Bool} {D : FIdx → Equiv.Perm Pt} (hD : IsDev β c D)
    (f : FIdx) (v : Pt) (hv : v ∈ faceSet f) : D f v = devV D v := by
  obtain ⟨i, rfl⟩ := (mem_faceSet_iff v f).1 hv
  unfold devV
  have h1 : D (faceAround v 1) v = D (faceAround v 0) v := pdev_step hD v 1
  have h2 : D (faceAround v 2) v = D (faceAround v 1) v := pdev_step hD v 2
  have h3 : D (faceAround v 3) v = D (faceAround v 2) v := pdev_step hD v 3
  have h4 : D (faceAround v 4) v = D (faceAround v 3) v := pdev_step hD v 4
  have h5 : D (faceAround v 5) v = D (faceAround v 4) v := pdev_step hD v 5
  fin_cases i
  · rfl
  · exact h1
  · exact h2.trans h1
  · exact h3.trans (h2.trans h1)
  · exact h4.trans (h3.trans (h2.trans h1))
  · exact h5.trans (h4.trans (h3.trans (h2.trans h1)))

theorem pdev_triCr_gperm (g : GE) (f : FIdx) : triCr (gperm g) f = 1 := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, s⟩ := f
  fin_cases k <;> cases s <;>
    simp [triCr, corners, cr, gperm_apply, gact, rotPow] <;> ring

theorem pdev_triCr_rperm (g : GE) (f : FIdx) : triCr (rperm g) f = -1 := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, s⟩ := f
  fin_cases k <;> cases s <;>
    simp [triCr, corners, cr, rperm_apply, gact, rotPow, conjL] <;> ring

theorem triCr_isAff {M : Equiv.Perm Pt} (hM : IsAff M) (f : FIdx) :
    triCr M f = affSgn M := by
  obtain ⟨g, hg | hg⟩ := hM
  · rw [hg, pdev_triCr_gperm, affSgn_gperm]
  · rw [hg, pdev_triCr_rperm, affSgn_rperm]

theorem pdev_affSgn_cases (M : Equiv.Perm Pt) : affSgn M = 1 ∨ affSgn M = -1 := by
  unfold affSgn
  split
  · left; rfl
  · right; rfl

theorem pdev_corners_mem (f : FIdx) :
    (corners f).1 ∈ faceSet f ∧ (corners f).2.1 ∈ faceSet f ∧ (corners f).2.2 ∈ faceSet f := by
  obtain ⟨x, y, s⟩ := f
  cases s <;> simp [corners, faceSet]

theorem pdev_triCr_congr {F G : Pt → Pt} (f : FIdx)
    (h : ∀ v ∈ faceSet f, F v = G v) : triCr F f = triCr G f := by
  obtain ⟨h1, h2, h3⟩ := pdev_corners_mem f
  unfold triCr
  rw [h _ h1, h _ h2, h _ h3]

theorem parity_signed {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) :
    ∃ Fv : Pt → Pt, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∀ g : GE, InG β g → ∀ z, Fv (gact g z) = Fv z) ∧
      ∀ f : FIdx, triCr Fv f = σ * colSign (c (cls β (faceSet f))) := by
  obtain ⟨D, hD, hA⟩ := develop_exists hβ hc
  let ψ : FIdx → ℤ := fun f => affSgn (D f) * colSign (c (cls β (faceSet f)))
  have hψ : ∀ e : EIdx, ψ (downOf e) = ψ (upOf e) := by
    intro e
    show affSgn (D (downOf e)) * colSign (c (cls β (faceSet (downOf e)))) =
      affSgn (D (upOf e)) * colSign (c (cls β (faceSet (upOf e))))
    rw [hD e]
    by_cases h : foldE β c e
    · rw [develop_tauE_pos h, affSgn_mul_reflE (hA _)]
      unfold foldE at h
      generalize c (cls β (faceSet (upOf e))) = a at h ⊢
      generalize c (cls β (faceSet (downOf e))) = b at h ⊢
      cases a <;> cases b <;> simp_all [colSign]
    · rw [develop_tauE_neg h, mul_one]
      unfold foldE at h
      rw [not_not] at h
      rw [h]
  refine ⟨devV D, ψ (0, 0, false), ?_, ?_, ?_⟩
  · show affSgn (D (0, 0, false)) * colSign (c (cls β (faceSet (0, 0, false)))) = 1 ∨
      affSgn (D (0, 0, false)) * colSign (c (cls β (faceSet (0, 0, false)))) = -1
    rcases pdev_affSgn_cases (D (0, 0, false)) with h | h <;> rw [h] <;>
      cases c (cls β (faceSet (0, 0, false))) <;> simp [colSign]
  · intro g hg z
    have hz : gact g z ∈ faceSet (gF g (faceAround z 0)) := by
      rw [faceSet_gF]
      exact Finset.mem_image_of_mem _ (mem_faceAround z 0)
    rw [← devV_face hD _ _ hz, develop_equivariant hβ hc hD hg, Equiv.Perm.mul_apply,
      ← gperm_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rfl
  · intro f
    have hcorn : triCr (devV D) f = triCr (D f) f :=
      pdev_triCr_congr f (fun v hv => (devV_face hD f v hv).symm)
    rw [hcorn, triCr_isAff (hA f)]
    have hc0 : ψ f = ψ (0, 0, false) := face_connected ψ hψ f (0, 0, false)
    rw [← hc0]
    show affSgn (D f) = affSgn (D f) * colSign (c (cls β (faceSet f))) *
      colSign (c (cls β (faceSet f)))
    rw [mul_assoc]
    cases c (cls β (faceSet f)) <;> simp [colSign]

end Schwartz
