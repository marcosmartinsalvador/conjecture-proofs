import conjectures.schwartz_eisenstein_isoperimetric.Cells

/-!
# The group `G_β` (Lemma 0 of `PROOF.md`), explicitly

An element `g = (k, t) : GE` is the map `z ↦ ω^k z + t`. `G_β` consists of the `g` with
`t ∈ Λ = (1 - ω) β L` (`InG β g`). `cls_eq_iff` identifies the classes of `Cell β`
(`Quot` of the generating rotations) with the orbits of these maps. `gF g`, `gE g` are the
actions of `g` on face and edge coordinates.
-/

namespace Schwartz

/-- `(k, t)` is the map `z ↦ ω^k z + t`. -/
abbrev GE := Fin 3 × Pt

def gact (g : GE) (z : Pt) : Pt := rotPow g.1 z + g.2

/-- Composition: `gact (gmul g h) = gact g ∘ gact h`. -/
def gmul (g h : GE) : GE := (g.1 + h.1, rotPow g.1 h.2 + g.2)

def ginv (g : GE) : GE := (-g.1, -rotPow (-g.1) g.2)

def gone : GE := (0, 0)

/-- `g ∈ G_β`: its translation part lies in `Λ = (1 - ω) β L`, `1 - ω = (2, -1)`. -/
def InG (β : Pt) (g : GE) : Prop := ∃ v : Pt, g.2 = emul (emul (2, -1) β) v

/-- The rotation by `ω` about `p`. -/
def rotAt (p : Pt) : GE := (1, p - rotPow 1 p)

theorem gact_gmul (g h : GE) (z : Pt) : gact (gmul g h) z = gact g (gact h z) := by
  simp only [gact, gmul, rotPow_add, rotPow_add_pt, add_assoc]

theorem gact_ginv (g : GE) (z : Pt) : gact (ginv g) (gact g z) = z := by
  simp only [gact, ginv, rotPow_add_pt, ← rotPow_add, neg_add_cancel, rotPow_zero]
  abel

theorem gact_ginv' (g : GE) (z : Pt) : gact g (gact (ginv g) z) = z := by
  simp only [gact, ginv, rotPow_add_pt, rotPow_neg, ← rotPow_add, add_neg_cancel, rotPow_zero]
  abel

theorem gact_gone (z : Pt) : gact gone z = z := by
  simp only [gact, gone, rotPow_zero, add_zero]

theorem gact_injective (g : GE) : Function.Injective (gact g) := by
  intro z w h
  rw [← gact_ginv g z, h, gact_ginv]

theorem gact_rotAt (p z : Pt) : gact (rotAt p) z = rot p z := by
  simp only [gact, rotAt, rot_eq, rotPow_sub_pt]
  abel

theorem gact_sub (g : GE) (z w : Pt) : gact g z - gact g w = rotPow g.1 (z - w) := by
  simp only [gact, rotPow_sub_pt]
  abel

theorem InG_gmul {β : Pt} {g h : GE} (hg : InG β g) (hh : InG β h) : InG β (gmul g h) := by
  obtain ⟨vg, hvg⟩ := hg
  obtain ⟨vh, hvh⟩ := hh
  refine ⟨rotPow g.1 vh + vg, ?_⟩
  simp only [gmul, hvg, hvh, rotPow_emul, emul_add]

theorem InG_ginv {β : Pt} {g : GE} (hg : InG β g) : InG β (ginv g) := by
  obtain ⟨v, hv⟩ := hg
  refine ⟨-rotPow (-g.1) v, ?_⟩
  simp only [ginv, hv, rotPow_emul, emul_neg]

theorem InG_gone (β : Pt) : InG β gone := by
  exact ⟨0, by simp only [gone, emul_zero]⟩

theorem InG_rotAt (β u : Pt) : InG β (rotAt (emul β u)) := by
  refine ⟨u, ?_⟩
  simp only [rotAt, rotPow, emul]
  ext <;> simp <;> ring


theorem group_gstep_eqv (β u : Pt) (s : Finset Pt) :
    Relation.EqvGen (GStep β) s (s.image (rot (emul β u))) :=
  Relation.EqvGen.rel _ _ ⟨u, rfl⟩

theorem group_image_gact_comp (g h : GE) (s : Finset Pt) :
    (s.image (gact h)).image (gact g) = s.image (gact (gmul g h)) := by
  rw [Finset.image_image]
  congr 1
  funext z
  simp only [Function.comp, gact_gmul]

theorem group_image_ginv (g : GE) (s : Finset Pt) :
    (s.image (gact g)).image (gact (ginv g)) = s := by
  rw [Finset.image_image]
  have : (gact (ginv g) ∘ gact g) = id := by
    funext z
    simp only [Function.comp, gact_ginv, id]
  rw [this, Finset.image_id]

/-- The translation part of an element of `G_β`, written by rotations about lattice points
`β u`: `z + (1 - ω) β v = rot_{β v} (rot_{β 0} (rot_{β 0} z))`. -/
theorem group_transl (β v z : Pt) :
    z + emul (emul (2, -1) β) v = rot (emul β v) (rot (emul β 0) (rot (emul β 0) z)) := by
  simp only [rot, emul, omg]
  ext <;> simp <;> ring

theorem group_rot0 (β z : Pt) : rotPow 1 z = rot (emul β 0) z := by
  simp only [rot, emul, omg, rotPow]
  ext <;> simp

theorem group_eqv_of_mem (β : Pt) (s : Finset Pt) (k : Fin 3) (v : Pt) :
    Relation.EqvGen (GStep β) s (s.image (gact (k, emul (emul (2, -1) β) v))) := by
  have key : ∀ s' : Finset Pt,
      Relation.EqvGen (GStep β) s' (s'.image (fun z => z + emul (emul (2, -1) β) v)) := by
    intro s'
    have h1 := group_gstep_eqv β 0 s'
    have h2 := group_gstep_eqv β 0 (s'.image (rot (emul β 0)))
    have h3 := group_gstep_eqv β v ((s'.image (rot (emul β 0))).image (rot (emul β 0)))
    have e : s'.image (fun z => z + emul (emul (2, -1) β) v) =
        ((s'.image (rot (emul β 0))).image (rot (emul β 0))).image (rot (emul β v)) := by
      simp only [Finset.image_image]
      congr 1
      funext z
      simp only [Function.comp, group_transl]
    rw [e]
    exact (h1.trans _ _ _ h2).trans _ _ _ h3
  have hr : ∀ s' : Finset Pt, Relation.EqvGen (GStep β) s' (s'.image (rotPow 1)) := by
    intro s'
    have e : s'.image (rotPow 1) = s'.image (rot (emul β 0)) := by
      congr 1
      funext z
      exact group_rot0 β z
    rw [e]
    exact group_gstep_eqv β 0 s'
  have hk : Relation.EqvGen (GStep β) s (s.image (rotPow k)) := by
    fin_cases k
    · have e : s.image (rotPow 0) = s := by
        have : rotPow 0 = id := funext rotPow_zero
        rw [this, Finset.image_id]
      simp only [Fin.zero_eta, e]
      exact Relation.EqvGen.refl _
    · exact hr s
    · have e : s.image (rotPow 2) = (s.image (rotPow 1)).image (rotPow 1) := by
        rw [Finset.image_image]
        congr 1
        funext z
        simp only [Function.comp]
        rw [← rotPow_add]
        rfl
      simp only [Fin.reduceFinMk, e]
      exact (hr s).trans _ _ _ (hr _)
  have e : s.image (gact (k, emul (emul (2, -1) β) v)) =
      (s.image (rotPow k)).image (fun z => z + emul (emul (2, -1) β) v) := by
    rw [Finset.image_image]
    rfl
  rw [e]
  exact hk.trans _ _ _ (key _)

/-- Lemma 0: the classes of `Cell β` are the orbits of the explicit group. -/
theorem cls_eq_iff (β : Pt) (s t : Finset Pt) :
    cls β s = cls β t ↔ ∃ g : GE, InG β g ∧ t = s.image (gact g) := by
  constructor
  · intro h
    have h' : Relation.EqvGen (GStep β) s t := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab =>
      obtain ⟨u, rfl⟩ := hab
      refine ⟨rotAt (emul β u), InG_rotAt β u, ?_⟩
      congr 1
      funext z
      exact (gact_rotAt _ z).symm
    | refl a =>
      refine ⟨gone, InG_gone β, ?_⟩
      have : gact gone = id := funext gact_gone
      rw [this, Finset.image_id]
    | symm a b _ ih =>
      obtain ⟨g, hg, rfl⟩ := ih
      exact ⟨ginv g, InG_ginv hg, (group_image_ginv g a).symm⟩
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨g, hg, rfl⟩ := ih1
      obtain ⟨h, hh, rfl⟩ := ih2
      exact ⟨gmul h g, InG_gmul hh hg, group_image_gact_comp h g a⟩
  · rintro ⟨⟨k, t0⟩, ⟨v, hv⟩, rfl⟩
    simp only at hv
    subst hv
    exact Quot.eqvGen_sound (group_eqv_of_mem β s k v)

/-! ## Action on face and edge coordinates -/

theorem group_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

theorem group_fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

/-- Rotation by `ω` about `0` on face coordinates. -/
def rotF1 (f : FIdx) : FIdx :=
  if f.2.2 = false then (-f.1 - f.2.1 - 1, f.1, false) else (-f.1 - f.2.1 - 2, f.1, true)

/-- Rotation by `ω` about `0` on edge coordinates (class `d` goes to `d - 1`). -/
def rotE1 (e : EIdx) : EIdx := (-e.1 - e.2.1 - 1, e.1, e.2.2 - 1)

def gF (g : GE) (f : FIdx) : FIdx :=
  let r := rotF1^[g.1.val] f
  (r.1 + g.2.1, r.2.1 + g.2.2, r.2.2)

def gE (g : GE) (e : EIdx) : EIdx :=
  let r := rotE1^[g.1.val] e
  (r.1 + g.2.1, r.2.1 + g.2.2, r.2.2)

theorem group_gF_0 (t : Pt) (f : FIdx) : gF (0, t) f = (f.1 + t.1, f.2.1 + t.2, f.2.2) := rfl

theorem group_gF_1 (t : Pt) (f : FIdx) :
    gF (1, t) f = ((rotF1 f).1 + t.1, (rotF1 f).2.1 + t.2, (rotF1 f).2.2) := rfl

theorem group_gF_2 (t : Pt) (f : FIdx) :
    gF (2, t) f = ((rotF1 (rotF1 f)).1 + t.1, (rotF1 (rotF1 f)).2.1 + t.2,
      (rotF1 (rotF1 f)).2.2) := rfl

theorem group_gE_0 (t : Pt) (e : EIdx) : gE (0, t) e = (e.1 + t.1, e.2.1 + t.2, e.2.2) := rfl

theorem group_gE_1 (t : Pt) (e : EIdx) :
    gE (1, t) e = ((rotE1 e).1 + t.1, (rotE1 e).2.1 + t.2, (rotE1 e).2.2) := rfl

theorem group_gE_2 (t : Pt) (e : EIdx) :
    gE (2, t) e = ((rotE1 (rotE1 e)).1 + t.1, (rotE1 (rotE1 e)).2.1 + t.2,
      (rotE1 (rotE1 e)).2.2) := rfl

theorem faceSet_gF (g : GE) (f : FIdx) : faceSet (gF g f) = (faceSet f).image (gact g) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, s⟩ := f
  rcases group_fin3_cases k with rfl | rfl | rfl <;> cases s <;> ext ⟨u, v⟩ <;>
    simp [group_gF_0, group_gF_1, group_gF_2, rotF1, faceSet, gact, rotPow] <;>
    (constructor <;> intro h <;> omega)

theorem edgeSet_gE (g : GE) (e : EIdx) : edgeSet (gE g e) = (edgeSet e).image (gact g) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, d⟩ := e
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin3_cases d with rfl | rfl | rfl <;> ext ⟨u, v⟩ <;>
    simp +decide [group_gE_0, group_gE_1, group_gE_2, rotE1, edgeSet, edgeA, edgeB, gact, rotPow] <;>
    (constructor <;> intro h <;> omega)

theorem gE_class (g : GE) (e : EIdx) : (gE g e).2.2 = e.2.2 - g.1 := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, d⟩ := e
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin3_cases d with rfl | rfl | rfl <;>
    simp +decide [group_gE_0, group_gE_1, group_gE_2, rotE1]

theorem upOf_gE (g : GE) (e : EIdx) : upOf (gE g e) = gF g (upOf e) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, d⟩ := e
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    simp +decide [group_gE_0, group_gE_1, group_gE_2, group_gF_0, group_gF_1, group_gF_2, rotE1,
      rotF1, upOf]

theorem downOf_gE (g : GE) (e : EIdx) : downOf (gE g e) = gF g (downOf e) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y, d⟩ := e
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin3_cases d with rfl | rfl | rfl <;>
    simp +decide [group_gE_0, group_gE_1, group_gE_2, group_gF_0, group_gF_1, group_gF_2, rotE1,
      rotF1, downOf] <;> omega

theorem gF_gmul (g h : GE) (f : FIdx) : gF (gmul g h) f = gF g (gF h f) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨l, c, d⟩ := h
  obtain ⟨x, y, s⟩ := f
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin3_cases l with rfl | rfl | rfl <;> cases s <;>
    simp [gmul, group_gF_0, group_gF_1, group_gF_2, rotF1, rotPow] <;> omega

theorem gE_gmul (g h : GE) (e : EIdx) : gE (gmul g h) e = gE g (gE h e) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨l, c, d⟩ := h
  obtain ⟨x, y, m⟩ := e
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin3_cases l with rfl | rfl | rfl <;>
    rcases group_fin3_cases m with rfl | rfl | rfl <;>
    simp +decide [gmul, group_gE_0, group_gE_1, group_gE_2, rotE1, rotPow] <;> omega

theorem gF_gone (f : FIdx) : gF gone f = f := by
  simp [gone, group_gF_0]

theorem gE_gone (e : EIdx) : gE gone e = e := by
  simp [gone, group_gE_0]

/-- The index shift `2 k` (mod 6) by which a rotation by `ω^k` moves the faces round a
vertex. -/
def sh (k : Fin 3) : Fin 6 := ⟨(2 * k.val) % 6, Nat.mod_lt _ (by norm_num)⟩

theorem group_sh_0 : sh 0 = 0 := rfl
theorem group_sh_1 : sh 1 = 2 := rfl
theorem group_sh_2 : sh 2 = 4 := rfl

theorem gF_faceAround (g : GE) (p : Pt) (i : Fin 6) :
    gF g (faceAround p i) = faceAround (gact g p) (i + sh g.1) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y⟩ := p
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [group_sh_0, group_sh_1, group_sh_2, group_gF_0, group_gF_1, group_gF_2, rotF1,
      faceAround, gact, rotPow] <;> omega

theorem gE_edgeAround (g : GE) (p : Pt) (i : Fin 6) :
    gE g (edgeAround p i) = edgeAround (gact g p) (i + sh g.1) := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨x, y⟩ := p
  rcases group_fin3_cases k with rfl | rfl | rfl <;>
    rcases group_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [group_sh_0, group_sh_1, group_sh_2, group_gE_0, group_gE_1, group_gE_2, rotE1,
      edgeAround, gact, rotPow] <;> omega

end Schwartz
