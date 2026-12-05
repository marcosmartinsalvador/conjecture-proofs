import conjectures.schwartz_eisenstein_isoperimetric.Degree
import conjectures.schwartz_eisenstein_isoperimetric.Dist
import conjectures.schwartz_eisenstein_isoperimetric.Reach

/-!
# Theorem 1 (bound): `f ≥ 3 h(β)`, hence `f² ≥ 9 N(β)`
-/

namespace Schwartz

attribute [local instance] Classical.propDecidable

/-- Every fold class has its two end classes at distance at most `1`. -/
theorem main_dedge {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) :
    ∀ q ∈ foldSet β c, vdist β (endsE β q).1 (endsE β q).2 ≤ 1 := by
  intro q hq
  rw [mem_foldSet hβ c, isFold_iff] at hq
  obtain ⟨e, rfl, -⟩ := hq
  rcases endsE_cls β e with h | h <;> rw [h]
  · exact vdist_edge β e
  · rw [vdist_symm]
    exact vdist_edge β e

theorem main_bound {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) :
    3 * hnorm β ≤ foldCount β c := by
  rw [foldCount_eq hβ c]
  obtain ⟨h1, h2, h3⟩ := vdist_cone hβ
  obtain ⟨r1, r2⟩ := reach_cones hβ hc
  exact euler_bound (foldSet β c) (endsE β) (vdist β) (vdist_self β) (vdist_symm β)
    (vdist_tri β) (main_dedge hβ c) (deg_even hβ hc) (vcls β 0) (vcls β β) (vcls β (-β))
    r1 r2 (hnorm β) h1 h2 h3

theorem claim_holds : BoundClaim := by
  intro β hβ c hc
  have hb := main_bound hβ hc
  refine ⟨hb, ?_⟩
  have h1 := normSq_le_hnorm_sq β
  have h2 : 3 * (hnorm β : ℤ) ≤ (foldCount β c : ℤ) := by exact_mod_cast hb
  have h3 : (0 : ℤ) ≤ 3 * (hnorm β : ℤ) := by positivity
  have h4 : (3 * (hnorm β : ℤ)) * (3 * (hnorm β : ℤ)) ≤
      (foldCount β c : ℤ) * (foldCount β c : ℤ) :=
    mul_le_mul h2 h2 h3 (le_trans h3 h2)
  nlinarith

end Schwartz
