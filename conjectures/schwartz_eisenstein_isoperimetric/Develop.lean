import conjectures.schwartz_eisenstein_isoperimetric.Affine

/-!
# The developing (folding) map of `PROOF.md` Lemma 2

`tauE β c e` is the reflection in the line of `e` if `e` is a fold of `c`, else `1`.
A *developing map* is a function `D` from faces to permutations of `Pt` with
`D (downOf e) = D (upOf e) * tauE β c e` for every edge `e` (`IsDev`). On the face `s` the
folding map `F` of `PROOF.md` is `D s`. For a good colouring one exists, with values lattice
isometries (`develop_exists`, from `poincare`), and every one is `G_β`-equivariant:
`D (g s) = D s * g⁻¹` (`develop_equivariant`; PROOF.md Lemma 2).
-/

namespace Schwartz

/-- The element carried by the edge `e`. -/
noncomputable def tauE (β : Pt) (c : Cell β → Bool) (e : EIdx) : Equiv.Perm Pt :=
  @ite _ (foldE β c e) (Classical.propDecidable _) (reflE e) 1

/-- `D` is a developing map of the colouring `c`. -/
def IsDev (β : Pt) (c : Cell β → Bool) (D : FIdx → Equiv.Perm Pt) : Prop :=
  ∀ e : EIdx, D (downOf e) = D (upOf e) * tauE β c e

theorem develop_tauE_pos {β : Pt} {c : Cell β → Bool} {e : EIdx} (h : foldE β c e) :
    tauE β c e = reflE e := by
  unfold tauE; rw [ite_eq_left h]

theorem develop_tauE_neg {β : Pt} {c : Cell β → Bool} {e : EIdx} (h : ¬ foldE β c e) :
    tauE β c e = 1 := by
  unfold tauE; rw [ite_eq_right h]

theorem tauE_mul_self (β : Pt) (c : Cell β → Bool) (e : EIdx) :
    tauE β c e * tauE β c e = 1 := by
  by_cases h : foldE β c e
  · rw [develop_tauE_pos h, reflE_mul_self]
  · rw [develop_tauE_neg h, mul_one]

theorem isAff_tauE (β : Pt) (c : Cell β → Bool) (e : EIdx) : IsAff (tauE β c e) := by
  by_cases h : foldE β c e
  · rw [develop_tauE_pos h]; exact isAff_reflE e
  · rw [develop_tauE_neg h]; exact isAff_one

/-- `tauE` is `G_β`-equivariant (the fold set is invariant, `foldE_gE`; conjugation of
reflections, `gperm_conj_reflE`). -/
theorem tauE_gE {β : Pt} (c : Cell β → Bool) {g : GE} (hg : InG β g) (e : EIdx) :
    tauE β c (gE g e) = gperm g * tauE β c e * (gperm g)⁻¹ := by
  by_cases h : foldE β c e
  · rw [develop_tauE_pos h, develop_tauE_pos ((foldE_gE c hg e).2 h), gperm_conj_reflE]
  · rw [develop_tauE_neg h, develop_tauE_neg (fun h' => h ((foldE_gE c hg e).1 h')),
      mul_one, mul_inv_cancel]

theorem develop_tauE_inv (β : Pt) (c : Cell β → Bool) (e : EIdx) :
    (tauE β c e)⁻¹ = tauE β c e :=
  inv_eq_of_mul_eq_one_right (tauE_mul_self β c e)

/-- Crossing the edge `e` in either direction multiplies by `tauE` on the right. -/
theorem isDev_up {β : Pt} {c : Cell β → Bool} {D : FIdx → Equiv.Perm Pt} (hD : IsDev β c D)
    (e : EIdx) : D (upOf e) = D (downOf e) * tauE β c e := by
  rw [hD e, mul_assoc, tauE_mul_self, mul_one]

/-- Going round `p`: `D` at `faceAround p i` from `D` at `faceAround p (i - 1)`. -/
theorem isDev_around {β : Pt} {c : Cell β → Bool} {D : FIdx → Equiv.Perm Pt}
    (hD : IsDev β c D) (p : Pt) (i : Fin 6) :
    D (faceAround p i) = D (faceAround p (i - 1)) * tauE β c (edgeAround p i) := by
  rcases sides_edgeAround p i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hD _
  · rw [← h1, ← h2]; exact isDev_up hD _

theorem develop_tauE_around (β : Pt) (c : Cell β → Bool) (p : Pt) (i : Fin 6) :
    tauE β c (edgeAround p i) =
      (if colAround β c p (i - 1) ≠ colAround β c p i then reflE (edgeAround p i) else 1) := by
  by_cases h : foldE β c (edgeAround p i)
  · rw [develop_tauE_pos h, ite_eq_left ((foldE_around β c p i).1 h)]
  · rw [develop_tauE_neg h, ite_eq_right (fun h' => h ((foldE_around β c p i).2 h'))]

/-- Existence (from `poincare` with `Γ = Equiv.Perm Pt`; the cocycle condition is
`reflE_cocycle` with `good6_around` and `foldE_around`), normalised so that all values are
lattice isometries (multiply on the left by the inverse of the value at one face; then
`face_connected` with the predicate `IsAff`). -/
theorem develop_exists {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) :
    ∃ D : FIdx → Equiv.Perm Pt, IsDev β c D ∧ ∀ f, IsAff (D f) := by
  obtain ⟨Φ, hΦ⟩ := poincare (tauE β c) (tauE_mul_self β c) (fun p => by
    rw [develop_tauE_around, develop_tauE_around, develop_tauE_around, develop_tauE_around,
      develop_tauE_around, develop_tauE_around]
    exact reflE_cocycle p (colAround β c p) (good6_around hβ hc p))
  let f0 : FIdx := (0, 0, false)
  let D : FIdx → Equiv.Perm Pt := fun f => (Φ f0)⁻¹ * Φ f
  have hD : IsDev β c D := by
    intro e
    show (Φ f0)⁻¹ * Φ (downOf e) = (Φ f0)⁻¹ * Φ (upOf e) * tauE β c e
    rw [hΦ e, mul_assoc]
  refine ⟨D, hD, ?_⟩
  have hψ : ∀ e : EIdx, IsAff (D (downOf e)) = IsAff (D (upOf e)) := by
    intro e
    apply propext
    constructor
    · intro h
      have := isAff_mul h (isAff_tauE β c e)
      rwa [← isDev_up hD] at this
    · intro h
      rw [hD e]
      exact isAff_mul h (isAff_tauE β c e)
  intro f
  have h0 : IsAff (D f0) := by
    simp only [D, inv_mul_cancel]
    exact isAff_one
  have hc0 : IsAff (D f) = IsAff (D f0) := face_connected (fun f => IsAff (D f)) hψ f f0
  rw [hc0]
  exact h0

/-- Two developing maps differ by a constant on the left. -/
theorem isDev_unique {β : Pt} {c : Cell β → Bool} {D D' : FIdx → Equiv.Perm Pt}
    (hD : IsDev β c D) (hD' : IsDev β c D') : ∃ C : Equiv.Perm Pt, ∀ f, D' f = C * D f := by
  let f0 : FIdx := (0, 0, false)
  refine ⟨D' f0 * (D f0)⁻¹, fun f => ?_⟩
  have hψ : ∀ e : EIdx, D' (downOf e) * (D (downOf e))⁻¹ = D' (upOf e) * (D (upOf e))⁻¹ := by
    intro e
    rw [hD e, hD' e, mul_inv_rev, develop_tauE_inv]
    simp only [mul_assoc, ← mul_assoc (tauE β c e), tauE_mul_self, one_mul]
  have hc0 : D' f * (D f)⁻¹ = D' f0 * (D f0)⁻¹ :=
    face_connected (fun f => D' f * (D f)⁻¹) hψ f f0
  rw [← hc0, inv_mul_cancel_right]

theorem develop_gperm_gmul (g h : GE) : gperm (gmul g h) = gperm g * gperm h := by
  ext z
  · simp only [gperm_apply, Equiv.Perm.mul_apply, gact_gmul]
  · simp only [gperm_apply, Equiv.Perm.mul_apply, gact_gmul]

theorem develop_gperm_gone : gperm gone = 1 := by
  ext z
  · simp only [gperm_apply, gact_gone, Equiv.Perm.one_apply]
  · simp only [gperm_apply, gact_gone, Equiv.Perm.one_apply]

/-- `E f := D (g f) * g` is again a developing map. -/
theorem develop_shift {β : Pt} {c : Cell β → Bool} {D : FIdx → Equiv.Perm Pt}
    (hD : IsDev β c D) {g : GE} (hg : InG β g) :
    IsDev β c (fun f => D (gF g f) * gperm g) := by
  intro e
  simp only
  rw [← downOf_gE, ← upOf_gE, hD, tauE_gE c hg]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- The equivariance at one element. -/
def DevelopEqv (D : FIdx → Equiv.Perm Pt) (g : GE) : Prop := ∀ f, D (gF g f) = D f * (gperm g)⁻¹

theorem develop_eqv_gmul {D : FIdx → Equiv.Perm Pt} {g h : GE} (hg : DevelopEqv D g)
    (hh : DevelopEqv D h) : DevelopEqv D (gmul g h) := by
  intro f
  rw [gF_gmul, hg, hh, develop_gperm_gmul, mul_inv_rev, mul_assoc]

theorem develop_eqv_gone (D : FIdx → Equiv.Perm Pt) : DevelopEqv D gone := by
  intro f
  rw [gF_gone, develop_gperm_gone, inv_one, mul_one]

theorem develop_eqv_rotAt {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c)
    {D : FIdx → Equiv.Perm Pt} (hD : IsDev β c D) {p : Pt} (hp : IsCone β p) :
    DevelopEqv D (rotAt p) := by
  obtain ⟨C, hC⟩ := isDev_unique hD (develop_shift hD (IsCone_rotAt hp))
  have hf : gF (rotAt p) (faceAround p 0) = faceAround p 2 := by
    rw [gF_faceAround, orbit_gact_rotAt_self]
    rfl
  have h2 := isDev_around hD p 2
  have h1 := isDev_around hD p 1
  have e21 : (2 : Fin 6) - 1 = 1 := rfl
  have e10 : (1 : Fin 6) - 1 = 0 := rfl
  rw [e21] at h2
  rw [e10] at h1
  rw [develop_tauE_pos (cone_folds hβ hc hp 2)] at h2
  rw [develop_tauE_pos (cone_folds hβ hc hp 1)] at h1
  have key := hC (faceAround p 0)
  rw [hf, h2, h1, mul_assoc, mul_assoc, ← mul_assoc (reflE _), reflE_star_third, mul_one] at key
  have hC1 : C = 1 := by
    have := congrArg (fun M => M * (D (faceAround p 0))⁻¹) key
    simp only [mul_inv_cancel, mul_inv_cancel_right] at this
    exact this.symm
  intro f
  have := hC f
  simp only [hC1, one_mul] at this
  rw [← this, mul_inv_cancel_right]

theorem develop_decomp (β : Pt) (g : GE) (hg : InG β g) :
    ∃ v : Pt, g = gmul (gmul (rotAt (emul β v)) (gmul (rotAt (emul β 0)) (rotAt (emul β 0))))
      (g.1, 0) := by
  obtain ⟨v, hv⟩ := hg
  refine ⟨v, ?_⟩
  obtain ⟨k, t⟩ := g
  simp only at hv
  subst hv
  rw [emul_zero]
  fin_cases k <;> simp [gmul, rotAt, emul, rotPow] <;> constructor <;> ring

/-- PROOF.md Lemma 2: every developing map of a good colouring is `G_β`-equivariant. -/
theorem develop_equivariant {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c)
    {D : FIdx → Equiv.Perm Pt} (hD : IsDev β c D) {g : GE} (hg : InG β g) (f : FIdx) :
    D (gF g f) = D f * (gperm g)⁻¹ := by
  have hrot : ∀ u, DevelopEqv D (rotAt (emul β u)) := fun u =>
    develop_eqv_rotAt hβ hc hD ⟨u, rfl⟩
  have hk : ∀ k : Fin 3, DevelopEqv D (k, 0) := by
    have e1 : ((1 : Fin 3), (0 : Pt)) = rotAt (emul β 0) := by
      rw [emul_zero]; simp [rotAt, rotPow]; rfl
    intro k
    fin_cases k
    · exact develop_eqv_gone D
    · show DevelopEqv D ((1 : Fin 3), (0 : Pt))
      rw [e1]; exact hrot 0
    · have e2 : ((2 : Fin 3), (0 : Pt)) = gmul (1, 0) (1, 0) := by
        simp [gmul, rotPow]; rfl
      show DevelopEqv D ((2 : Fin 3), (0 : Pt))
      rw [e2, e1]; exact develop_eqv_gmul (hrot 0) (hrot 0)
  obtain ⟨v, hv⟩ := develop_decomp β g hg
  rw [hv]
  exact develop_eqv_gmul (develop_eqv_gmul (hrot v) (develop_eqv_gmul (hrot 0) (hrot 0)))
    (hk _) f

end Schwartz
