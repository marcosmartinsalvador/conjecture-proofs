import conjectures.schwartz_eisenstein_isoperimetric.Main

/-!
# Lattice isometries as permutations of `Pt`

`gperm g` is `z ↦ ω^k z + t` (`g = (k, t)`), `rperm g` is `z ↦ ω^k conj(z) + t`, where
`conjL (x + y α) = (x + y) - y α` is complex conjugation. `reflE e` is the reflection in the
lattice line through the edge `e`: for an edge of class `d` through `q = edgeA e` it is
`z ↦ ω^d conj(z - q) + q`. `IsAff M`: `M` is one of these maps; `affSgn M` is `1` for the
orientation preserving ones (`gperm`) and `-1` otherwise.
-/

namespace Schwartz

/-- Complex conjugation on the lattice: `conj(x + y α) = (x + y) - y α`. -/
def conjL (z : Pt) : Pt := (z.1 + z.2, -z.2)

theorem conjL_conjL (z : Pt) : conjL (conjL z) = z := by
  obtain ⟨x, y⟩ := z
  simp [conjL]

/-- The orientation preserving isometry `gact g` as a permutation. -/
def gperm (g : GE) : Equiv.Perm Pt :=
  ⟨gact g, gact (ginv g), gact_ginv g, gact_ginv' g⟩

/-- The orientation reversing isometry `z ↦ gact g (conj z)` as a permutation. -/
def rperm (g : GE) : Equiv.Perm Pt :=
  ⟨fun z => gact g (conjL z), fun z => conjL (gact (ginv g) z),
    fun z => by simp only [gact_ginv, conjL_conjL],
    fun z => by simp only [conjL_conjL, gact_ginv']⟩

/-- The reflection in the lattice line through the edge `e`. -/
def reflE (e : EIdx) : Equiv.Perm Pt :=
  rperm (e.2.2, edgeA e - rotPow e.2.2 (conjL (edgeA e)))

/-- `M` is a lattice isometry. -/
def IsAff (M : Equiv.Perm Pt) : Prop := ∃ g : GE, M = gperm g ∨ M = rperm g

/-- The orientation sign of a lattice isometry (`-1` also for non-isometries). -/
noncomputable def affSgn (M : Equiv.Perm Pt) : ℤ :=
  @ite _ (∃ g : GE, M = gperm g) (Classical.propDecidable _) 1 (-1)

theorem gperm_apply (g : GE) (z : Pt) : gperm g z = gact g z := rfl

theorem rperm_apply (g : GE) (z : Pt) : rperm g z = gact g (conjL z) := rfl

theorem affine_conjL_add (z w : Pt) : conjL (z + w) = conjL z + conjL w := by
  obtain ⟨a, b⟩ := z; obtain ⟨c, d⟩ := w
  simp only [conjL, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring

theorem affine_conjL_neg (z : Pt) : conjL (-z) = -conjL z := by
  obtain ⟨a, b⟩ := z
  simp only [conjL, Prod.neg_mk, neg_add]

theorem affine_conjL_rotPow (k : Fin 3) (z : Pt) : conjL (rotPow k z) = rotPow (-k) (conjL z) := by
  obtain ⟨a, b⟩ := z
  rcases group_fin3_cases k with rfl | rfl | rfl <;> simp +decide [conjL, rotPow] <;> ring

theorem affine_gperm_mul_gperm (g h : GE) : gperm g * gperm h = gperm (gmul g h) := by
  ext1 z; simp only [Equiv.Perm.mul_apply, gperm_apply, gact_gmul]

theorem affine_gperm_mul_rperm (g h : GE) : gperm g * rperm h = rperm (gmul g h) := by
  ext1 z; simp only [Equiv.Perm.mul_apply, gperm_apply, rperm_apply, gact_gmul]

theorem affine_rperm_mul_gperm (g h : GE) :
    rperm g * gperm h = rperm (g.1 - h.1, rotPow g.1 (conjL h.2) + g.2) := by
  ext1 z
  simp only [Equiv.Perm.mul_apply, gperm_apply, rperm_apply, gact, affine_conjL_add,
    affine_conjL_rotPow, rotPow_add_pt, ← rotPow_add, sub_eq_add_neg]
  abel

theorem affine_rperm_mul_rperm (g h : GE) :
    rperm g * rperm h = gperm (g.1 - h.1, rotPow g.1 (conjL h.2) + g.2) := by
  ext1 z
  simp only [Equiv.Perm.mul_apply, gperm_apply, rperm_apply, gact, affine_conjL_add,
    affine_conjL_rotPow, rotPow_add_pt, ← rotPow_add, sub_eq_add_neg, conjL_conjL]
  abel

theorem affine_gperm_inv (g : GE) : (gperm g)⁻¹ = gperm (ginv g) := by
  ext1 z; rfl

theorem affine_rperm_inv (g : GE) : (rperm g)⁻¹ = rperm (g.1, -rotPow g.1 (conjL g.2)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [affine_rperm_mul_rperm]
  ext1 z
  simp only [gperm_apply, Equiv.Perm.one_apply, gact, sub_self, rotPow_zero,
    affine_conjL_neg, affine_conjL_rotPow, rotPow_neg, ← rotPow_add, add_neg_cancel, conjL_conjL]
  abel

theorem affine_gperm_zero : gperm (0, 0) = 1 := by
  ext1 z; simp only [gperm_apply, gact, rotPow_zero, add_zero, Equiv.Perm.one_apply]

theorem affine_reflE_apply (e : EIdx) (z : Pt) :
    reflE e z = rotPow e.2.2 (conjL (z - edgeA e)) + edgeA e := by
  simp only [reflE, rperm_apply, gact, sub_eq_add_neg, affine_conjL_add, affine_conjL_neg,
    rotPow_add_pt, rotPow_neg]
  abel

/-! ### Reflections -/

theorem reflE_mul_self (e : EIdx) : reflE e * reflE e = 1 := by
  ext1 z
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, affine_reflE_apply, add_sub_cancel_right,
    affine_conjL_rotPow, conjL_conjL, ← rotPow_add, add_neg_cancel, rotPow_zero, sub_add_cancel]

theorem reflE_edgeA (e : EIdx) : reflE e (edgeA e) = edgeA e := by
  simp only [affine_reflE_apply, sub_self]
  obtain ⟨x, y, d⟩ := e
  rcases group_fin3_cases d with rfl | rfl | rfl <;> simp +decide [conjL, rotPow]

theorem reflE_edgeB (e : EIdx) : reflE e (edgeB e) = edgeB e := by
  simp only [affine_reflE_apply]
  obtain ⟨x, y, d⟩ := e
  rcases group_fin3_cases d with rfl | rfl | rfl <;>
    simp +decide [conjL, rotPow, edgeA, edgeB, Prod.ext_iff] <;> omega

/-- Conjugating the reflection in the line of `e` by `g` gives the reflection in the line of
`g e`. -/
theorem gperm_conj_reflE (g : GE) (e : EIdx) :
    gperm g * reflE e * (gperm g)⁻¹ = reflE (gE g e) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 z
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, d⟩ := e
  obtain ⟨u, v⟩ := z
  simp only [Equiv.Perm.mul_apply, affine_reflE_apply, gperm_apply]
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin3_cases d with rfl | rfl | rfl <;>
    simp +decide [group_gE_0, group_gE_1, group_gE_2, rotE1, conjL, rotPow, edgeA, gact,
      Prod.ext_iff] <;> constructor <;> ring

theorem affine_around0 (p z : Pt) : reflE (edgeAround p 0) z = rotPow 0 (conjL (z - p)) + p := by
  obtain ⟨u, v⟩ := z; obtain ⟨p1, p2⟩ := p
  simp +decide [affine_reflE_apply, edgeAround, edgeA, conjL, rotPow]

theorem affine_around1 (p z : Pt) : reflE (edgeAround p 1) z = rotPow 1 (conjL (z - p)) + p := by
  obtain ⟨u, v⟩ := z; obtain ⟨p1, p2⟩ := p
  simp +decide [affine_reflE_apply, edgeAround, edgeA, conjL, rotPow]

theorem affine_around2 (p z : Pt) : reflE (edgeAround p 2) z = rotPow 2 (conjL (z - p)) + p := by
  obtain ⟨u, v⟩ := z; obtain ⟨p1, p2⟩ := p
  simp +decide [affine_reflE_apply, edgeAround, edgeA, conjL, rotPow]

theorem affine_around3 (p z : Pt) : reflE (edgeAround p 3) z = rotPow 0 (conjL (z - p)) + p := by
  obtain ⟨u, v⟩ := z; obtain ⟨p1, p2⟩ := p
  refine Prod.ext ?_ ?_ <;> simp +decide [affine_reflE_apply, edgeAround, edgeA, conjL, rotPow] <;> ring

theorem affine_around4 (p z : Pt) : reflE (edgeAround p 4) z = rotPow 1 (conjL (z - p)) + p := by
  obtain ⟨u, v⟩ := z; obtain ⟨p1, p2⟩ := p
  refine Prod.ext ?_ ?_ <;> simp +decide [affine_reflE_apply, edgeAround, edgeA, conjL, rotPow] <;> ring

theorem affine_around5 (p z : Pt) : reflE (edgeAround p 5) z = rotPow 2 (conjL (z - p)) + p := by
  obtain ⟨u, v⟩ := z; obtain ⟨p1, p2⟩ := p
  refine Prod.ext ?_ ?_ <;> simp +decide [affine_reflE_apply, edgeAround, edgeA, conjL, rotPow] <;> ring

/-- The cocycle round a point: for a good pattern of colours the product of the
reflections in the fold lines through `p`, in the order used by `poincare`, is `1`. -/
theorem reflE_cocycle (p : Pt) (col : Fin 6 → Bool) (h : good6 col) :
    (if col 0 ≠ col 1 then reflE (edgeAround p 1) else 1) *
      (if col 1 ≠ col 2 then reflE (edgeAround p 2) else 1) *
      (if col 2 ≠ col 3 then reflE (edgeAround p 3) else 1) *
      (if col 3 ≠ col 4 then reflE (edgeAround p 4) else 1) *
      (if col 4 ≠ col 5 then reflE (edgeAround p 5) else 1) *
      (if col 5 ≠ col 0 then reflE (edgeAround p 0) else 1) = 1 := by
  have hg : ∀ c : Fin 6 → Bool, good6 c →
      ((c 0).toNat + (c 1).toNat + (c 2).toNat + (c 3).toNat + (c 4).toNat + (c 5).toNat) % 3
        = 0 := by
    unfold good6; decide
  have hc := hg col h
  ext1 z
  obtain ⟨u, v⟩ := z
  obtain ⟨p1, p2⟩ := p
  cases h0 : col 0 <;> cases h1 : col 1 <;> cases h2 : col 2 <;> cases h3 : col 3 <;>
    cases h4 : col 4 <;> cases h5 : col 5 <;> simp only [h0, h1, h2, h3, h4, h5] at hc ⊢ <;>
    (try simp at hc) <;> refine Prod.ext ?_ ?_ <;>
    simp +decide [Equiv.Perm.mul_apply, affine_around0, affine_around1, affine_around2,
      affine_around3, affine_around4, affine_around5, conjL, rotPow] <;> ring

/-- Two consecutive reflections at `p` undo the rotation by `ω` about `p` (affine form of
`star_third`, `i = 0`). -/
theorem reflE_star_third (p : Pt) :
    reflE (edgeAround p 1) * reflE (edgeAround p 2) * gperm (rotAt p) = 1 := by
  ext1 z
  obtain ⟨u, v⟩ := z; obtain ⟨p1, p2⟩ := p
  simp +decide [affine_around1, affine_around2, gperm_apply, gact, rotAt, conjL, rotPow,
    Prod.ext_iff]
  constructor <;> ring

/-- If the product of two reflections is the rotation by `ω⁻¹` about `p`, both lines pass
through `p`. -/
theorem reflE_pair_fix (p : Pt) (e e' : EIdx)
    (h : reflE e * reflE e' = (gperm (rotAt p))⁻¹) : reflE e p = p ∧ reflE e' p = p := by
  rw [eq_inv_iff_mul_eq_one] at h
  have h0 := Equiv.congr_fun h (0, 0)
  have h1 := Equiv.congr_fun h (1, 0)
  have h2 := Equiv.congr_fun h (0, 1)
  obtain ⟨a, b, d⟩ := e
  obtain ⟨a', b', d'⟩ := e'
  obtain ⟨p1, p2⟩ := p
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, affine_reflE_apply, gperm_apply] at h0 h1 h2 ⊢
  rcases group_fin3_cases d with rfl | rfl | rfl <;>
    rcases group_fin3_cases d' with rfl | rfl | rfl <;>
    simp +decide [gact, rotAt, rotPow, conjL, edgeA, Prod.ext_iff] at h0 h1 h2 ⊢ <;> omega

/-- A reflection is not a rotation (a product of reflections of odd length is orientation
reversing): used for "the number of folds crossed is not 0". -/
theorem gperm_rotAt_ne_one (p : Pt) : (gperm (rotAt p))⁻¹ ≠ 1 := by
  intro h
  rw [inv_eq_one] at h
  have h0 := Equiv.congr_fun h (0, 0)
  have h1 := Equiv.congr_fun h (1, 0)
  obtain ⟨p1, p2⟩ := p
  simp +decide [gperm_apply, gact, rotAt, rotPow, Prod.ext_iff] at h0 h1
  omega

/-! ### Lattice isometries and their sign -/

theorem isAff_one : IsAff 1 := ⟨(0, 0), Or.inl affine_gperm_zero.symm⟩

theorem isAff_gperm (g : GE) : IsAff (gperm g) := ⟨g, Or.inl rfl⟩

theorem isAff_reflE (e : EIdx) : IsAff (reflE e) := ⟨_, Or.inr rfl⟩

theorem isAff_mul {M M' : Equiv.Perm Pt} (h : IsAff M) (h' : IsAff M') : IsAff (M * M') := by
  rcases h with ⟨g, rfl | rfl⟩ <;> rcases h' with ⟨g', rfl | rfl⟩
  · exact ⟨_, Or.inl (affine_gperm_mul_gperm g g')⟩
  · exact ⟨_, Or.inr (affine_gperm_mul_rperm g g')⟩
  · exact ⟨_, Or.inr (affine_rperm_mul_gperm g g')⟩
  · exact ⟨_, Or.inl (affine_rperm_mul_rperm g g')⟩

theorem isAff_inv {M : Equiv.Perm Pt} (h : IsAff M) : IsAff M⁻¹ := by
  rcases h with ⟨g, rfl | rfl⟩
  · exact ⟨_, Or.inl (affine_gperm_inv g)⟩
  · exact ⟨_, Or.inr (affine_rperm_inv g)⟩

theorem affine_gperm_ne_rperm (g g' : GE) : gperm g ≠ rperm g' := by
  intro h
  have h0 := Equiv.congr_fun h (0, 0)
  have h1 := Equiv.congr_fun h (1, 0)
  have h2 := Equiv.congr_fun h (0, 1)
  obtain ⟨k, a, b⟩ := g
  obtain ⟨k', a', b'⟩ := g'
  simp only [gperm_apply, rperm_apply] at h0 h1 h2
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin3_cases k' with rfl | rfl | rfl <;>
    simp +decide [gact, rotPow, conjL, Prod.ext_iff] at h0 h1 h2 <;> omega

theorem affSgn_gperm (g : GE) : affSgn (gperm g) = 1 := by
  unfold affSgn
  split_ifs with hx
  · rfl
  · exact absurd ⟨g, rfl⟩ hx

theorem affSgn_rperm (g : GE) : affSgn (rperm g) = -1 := by
  unfold affSgn
  split_ifs with hx
  · obtain ⟨g', h'⟩ := hx
    exact absurd h'.symm (affine_gperm_ne_rperm g' g)
  · rfl

theorem affSgn_mul_reflE {M : Equiv.Perm Pt} (h : IsAff M) (e : EIdx) :
    affSgn (M * reflE e) = -affSgn M := by
  rcases h with ⟨g, rfl | rfl⟩
  · rw [show reflE e = rperm _ from rfl, affine_gperm_mul_rperm, affSgn_rperm, affSgn_gperm]
  · rw [show reflE e = rperm _ from rfl, affine_rperm_mul_rperm, affSgn_rperm, affSgn_gperm,
      neg_neg]

theorem affSgn_mul_gperm {M : Equiv.Perm Pt} (h : IsAff M) (g : GE) :
    affSgn (M * gperm g) = affSgn M := by
  rcases h with ⟨g', rfl | rfl⟩
  · rw [affine_gperm_mul_gperm, affSgn_gperm, affSgn_gperm]
  · rw [affine_rperm_mul_gperm, affSgn_rperm, affSgn_rperm]

theorem affSgn_mul_inv_gperm {M : Equiv.Perm Pt} (h : IsAff M) (g : GE) :
    affSgn (M * (gperm g)⁻¹) = affSgn M := by
  rw [affine_gperm_inv]
  exact affSgn_mul_gperm h _

end Schwartz
