import conjectures.schwartz_eisenstein_isoperimetric.Main
import conjectures.schwartz_eisenstein_isoperimetric.Statement

/-!
# `𝒯(β)` has `2 N(β)` faces

`Λ = (1 - ω) β L` is the translation part of `G_β` (`Group.lean`). It is the image of the
injective linear map `z ↦ γ z`, `γ = (1 - ω) β`, whose determinant is `N(γ) = 3 N(β)`, so
`L / Λ` has `3 N(β)` elements (Mathlib, `Submodule.natAbs_det_equiv`). The faces of `𝒯`
modulo `Λ` are `L / Λ × Bool`, `6 N(β)` classes; the rotations `k = 0, 1, 2` act on them
freely, and the classes of faces of `𝒯(β)` are the orbits, so there are `2 N(β)` of them.
-/

namespace Schwartz

/-- Multiplication by a fixed Eisenstein integer, as a `ℤ`-linear map. -/
def fcMulLin (γ : Pt) : Pt →ₗ[ℤ] Pt where
  toFun := emul γ
  map_add' z w := emul_add γ z w
  map_smul' c z := by
    obtain ⟨a, b⟩ := γ
    obtain ⟨x, y⟩ := z
    ext <;> simp [emul] <;> ring

theorem fcMulLin_apply (γ z : Pt) : fcMulLin γ z = emul γ z := rfl

theorem fcMulLin_injective {γ : Pt} (hγ : γ ≠ 0) : Function.Injective (fcMulLin γ) := by
  intro z w h
  rw [fcMulLin_apply, fcMulLin_apply] at h
  have h1 : emul γ (z - w) = 0 := by rw [emul_sub, h, sub_self]
  have h2 : normSq (emul γ (z - w)) = 0 := by rw [h1]; simp [normSq]
  rw [normSq_emul] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd ((normSq_eq_zero γ).1 h3) hγ
  · exact sub_eq_zero.1 ((normSq_eq_zero _).1 h3)

theorem fcMulLin_det (γ : Pt) : LinearMap.det (fcMulLin γ) = normSq γ := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℤ), Matrix.det_fin_two]
  obtain ⟨a, b⟩ := γ
  simp [LinearMap.toMatrix_apply, fcMulLin_apply, emul, normSq]
  ring

/-- The sublattice `γ L`. -/
def fcSub (γ : Pt) : Submodule ℤ Pt := LinearMap.range (fcMulLin γ)

theorem fc_mem_fcSub (γ z : Pt) : z ∈ fcSub γ ↔ ∃ v, z = emul γ v := by
  simp only [fcSub, LinearMap.mem_range, fcMulLin_apply]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩

/-- For `γ ≠ 0` the quotient `L / γ L` has `N(γ)` elements. -/
theorem fc_card_quot {γ : Pt} (hγ : γ ≠ 0) :
    (Nat.card (Pt ⧸ fcSub γ) : ℤ) = normSq γ := by
  let e : Pt ≃ₗ[ℤ] fcSub γ := LinearEquiv.ofInjective (fcMulLin γ) (fcMulLin_injective hγ)
  have h := Submodule.natAbs_det_equiv (fcSub γ) e.toAddEquiv
  have hcomp : (fcSub γ).subtype ∘ₗ AddMonoidHom.toIntLinearMap (e.toAddEquiv : Pt →+ fcSub γ)
      = fcMulLin γ := by
    ext <;> rfl
  rw [hcomp, fcMulLin_det] at h
  rw [← h, Int.natCast_natAbs, abs_of_nonneg (normSq_nonneg γ)]

/-! ## Classes of faces modulo the translations `Λ = (1 - ω) β L` -/

/-- The translation lattice `Λ = (1 - ω) β L` of `G_β`. -/
def fcLam (β : Pt) : Submodule ℤ Pt := fcSub (emul (2, -1) β)

theorem fc_mem_fcLam (β z : Pt) : z ∈ fcLam β ↔ ∃ v, z = emul (emul (2, -1) β) v :=
  fc_mem_fcSub _ z

/-- `L / Λ` has `3 N(β)` elements. -/
theorem fc_card_lam {β : Pt} (hβ : β ≠ 0) :
    (Nat.card (Pt ⧸ fcLam β) : ℤ) = 3 * normSq β := by
  have hγ : emul (2, -1) β ≠ 0 := by
    intro h
    have h2 : normSq (emul (2, -1) β) = 0 := by rw [h]; simp [normSq]
    rw [normSq_emul, orbit_normSq_two_neg_one] at h2
    exact hβ ((normSq_eq_zero β).1 (by linarith))
  rw [fcLam, fc_card_quot hγ, normSq_emul, orbit_normSq_two_neg_one]

theorem fc_finite_lam {β : Pt} (hβ : β ≠ 0) : Finite (Pt ⧸ fcLam β) := by
  apply Nat.finite_of_card_ne_zero
  have h := fc_card_lam hβ
  have h2 := finite_normSq_pos hβ
  omega

/-- The class of a face of `𝒯` modulo the translations by `Λ`. -/
def fcPi (β : Pt) (f : FIdx) : (Pt ⧸ fcLam β) × Bool :=
  (Submodule.Quotient.mk (f.1, f.2.1), f.2.2)

theorem fcPi_surjective (β : Pt) : Function.Surjective (fcPi β) := by
  rintro ⟨q, b⟩
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨(p.1, p.2, b), rfl⟩

theorem fcPi_eq_iff (β : Pt) (f f' : FIdx) :
    fcPi β f = fcPi β f' ↔ (f.1, f.2.1) - (f'.1, f'.2.1) ∈ fcLam β ∧ f.2.2 = f'.2.2 := by
  simp only [fcPi, Prod.mk.injEq, Submodule.Quotient.eq]

/-- Faces with the same class modulo `Λ` have the same class in `𝒯(β)`. -/
theorem fc_cls_of_pi {β : Pt} {f f' : FIdx} (h : fcPi β f = fcPi β f') :
    cls β (faceSet f) = cls β (faceSet f') := by
  rw [fcPi_eq_iff, fc_mem_fcLam] at h
  obtain ⟨⟨v, hv⟩, hb⟩ := h
  have hg : InG β ((0 : Fin 3), emul (emul (2, -1) β) v) := ⟨v, rfl⟩
  have e : gF ((0 : Fin 3), emul (emul (2, -1) β) v) f' = f := by
    rw [group_gF_0, ← hv]
    obtain ⟨x, y, b⟩ := f
    obtain ⟨x', y', b'⟩ := f'
    simp only at hb ⊢
    subst hb
    simp
  rw [← e, cls_faceSet_gF hg]

/-- The translation part does not change the class modulo `Λ`. -/
theorem fc_pi_gF (β : Pt) (k : Fin 3) (v : Pt) (f : FIdx) :
    fcPi β (gF (k, emul (emul (2, -1) β) v) f) = fcPi β (gF (k, 0) f) := by
  rw [fcPi_eq_iff, fc_mem_fcLam]
  refine ⟨⟨v, ?_⟩, rfl⟩
  simp only [gF]
  ext <;> simp

/-- Faces with the same class in `𝒯(β)`: the second is, modulo `Λ`, a rotation of the
first about `0`. -/
theorem fc_pi_of_cls {β : Pt} {f f' : FIdx} (h : cls β (faceSet f) = cls β (faceSet f')) :
    ∃ k : Fin 3, fcPi β f' = fcPi β (gF (k, 0) f) := by
  obtain ⟨⟨k, t⟩, ⟨v, hv⟩, ht⟩ := (cls_eq_iff β _ _).1 h
  simp only at hv
  subst hv
  rw [← faceSet_gF] at ht
  have := faceSet_injective ht
  subst this
  exact ⟨k, fc_pi_gF β k v f⟩

/-- The three rotations of a face about `0` lie in different classes modulo `Λ`. -/
theorem fc_rot_distinct (β : Pt) (f : FIdx) (k k' : Fin 3)
    (h : fcPi β (gF (k, 0) f) = fcPi β (gF (k', 0) f)) : k = k' := by
  rw [fcPi_eq_iff, fc_mem_fcLam] at h
  obtain ⟨⟨v, hv⟩, hb⟩ := h
  rw [emul_assoc] at hv
  have h3 := (mem_one_sub_omg _).1 ⟨_, hv⟩
  obtain ⟨x, y, b⟩ := f
  fin_cases k <;> fin_cases k' <;> cases b <;>
    simp [gF, rotF1] at h3 hb ⊢ <;> omega

theorem fc_cls_rot (β : Pt) (k : Fin 3) (f : FIdx) :
    cls β (faceSet (gF (k, 0) f)) = cls β (faceSet f) :=
  cls_faceSet_gF ⟨0, by rw [emul_zero]⟩ f

/-- A map all of whose fibres have three elements. -/
theorem fc_card_fibers {X Y : Type*} [Fintype X] [DecidableEq Y] (F : X → Y)
    (h : ∀ x, (Finset.univ.filter (fun y => F y = F x)).card = 3) :
    Fintype.card X = (Set.range F).ncard * 3 := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image F Finset.univ,
    Finset.sum_const_nat (m := 3)]
  · rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · intro b hb
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
    exact h x

/-- There are `6 N(β)` classes of faces of `𝒯` modulo the translations by `Λ`. -/
theorem fc_card_faces_mod_lam {β : Pt} (hβ : β ≠ 0) :
    (Nat.card ((Pt ⧸ fcLam β) × Bool) : ℤ) = 6 * normSq β := by
  have := fc_finite_lam hβ
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  push_cast
  rw [fc_card_lam hβ]
  ring

/-- `𝒯(β)` has `2 N(β)` faces. -/
theorem face_count_claim : FaceCountClaim := by
  classical
  intro β hβ
  have := fc_finite_lam hβ
  let _ : Fintype (Pt ⧸ fcLam β) := Fintype.ofFinite _
  let F : (Pt ⧸ fcLam β) × Bool → Cell β :=
    fun x => cls β (faceSet (Function.surjInv (fcPi_surjective β) x))
  have hF : ∀ f, F (fcPi β f) = cls β (faceSet f) := fun f =>
    fc_cls_of_pi (Function.surjInv_eq (fcPi_surjective β) (fcPi β f))
  have hrange : Set.range F = faceCells β := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, isFace_faceSet _, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨f, rfl⟩ := (isFace_iff s).1 hs
      exact ⟨fcPi β f, hF f⟩
  have hfib : ∀ x, (Finset.univ.filter (fun y => F y = F x)).card = 3 := by
    intro x
    obtain ⟨f, rfl⟩ := fcPi_surjective β x
    have e : Finset.univ.filter (fun y => F y = F (fcPi β f)) =
        Finset.univ.image (fun k : Fin 3 => fcPi β (gF (k, 0) f)) := by
      ext y
      obtain ⟨f', rfl⟩ := fcPi_surjective β y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hF]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := fc_pi_of_cls h.symm
        exact ⟨k, hk.symm⟩
      · rintro ⟨k, hk⟩
        rw [← fc_cls_rot β k f, ← hF, ← hF, hk]
    rw [e, Finset.card_image_of_injective _ (fun k k' h => fc_rot_distinct β f k k' h)]
    rfl
  have hc := fc_card_fibers F hfib
  have h6 := fc_card_faces_mod_lam hβ
  rw [Nat.card_eq_fintype_card, hc, hrange] at h6
  push_cast at h6
  linarith

end Schwartz
