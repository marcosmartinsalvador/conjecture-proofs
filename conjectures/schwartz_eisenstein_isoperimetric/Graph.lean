import conjectures.schwartz_eisenstein_isoperimetric.Finite
import conjectures.schwartz_eisenstein_isoperimetric.Euler

/-!
# The fold graph of `𝒯(β)` as a multigraph

Vertices: `VCell β`, the `G_β`-orbits of lattice points. Edges: the fold classes
(`foldSet`), each with its two end classes (`endsE`).
-/

namespace Schwartz

attribute [local instance] Classical.propDecidable

/-- Two lattice points in one `G_β`-orbit. -/
def vrel (β : Pt) (a b : Pt) : Prop := ∃ g : GE, InG β g ∧ b = gact g a

/-- Vertices of `𝒯(β)`. -/
abbrev VCell (β : Pt) := Quot (vrel β)

def vcls (β : Pt) (a : Pt) : VCell β := Quot.mk (vrel β) a

theorem graph_vrel_equiv (β : Pt) : Equivalence (vrel β) where
  refl a := ⟨gone, InG_gone β, (gact_gone a).symm⟩
  symm := by
    rintro a b ⟨g, hg, rfl⟩
    exact ⟨ginv g, InG_ginv hg, (gact_ginv g a).symm⟩
  trans := by
    rintro a b c ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨gmul h g, InG_gmul hh hg, (gact_gmul h g a).symm⟩

theorem vcls_eq_iff (β a b : Pt) : vcls β a = vcls β b ↔ ∃ g : GE, InG β g ∧ b = gact g a := by
  constructor
  · intro h
    exact (graph_vrel_equiv β).eqvGen_iff.mp (Quot.eqvGen_exact h)
  · intro h
    exact Quot.eqvGen_sound ((graph_vrel_equiv β).eqvGen_iff.mpr h)

theorem vcls_eq_iff_cls (β a b : Pt) : vcls β a = vcls β b ↔ cls β {a} = cls β {b} := by
  rw [vcls_eq_iff, cls_eq_iff]
  simp only [Finset.image_singleton, Finset.singleton_inj]

theorem vcls_gact {β : Pt} {g : GE} (hg : InG β g) (a : Pt) : vcls β (gact g a) = vcls β a := by
  rw [vcls_eq_iff]
  exact ⟨ginv g, InG_ginv hg, (gact_ginv g a).symm⟩

theorem vcls_surj (β : Pt) (X : VCell β) : ∃ a, vcls β a = X := by
  induction X using Quot.ind with
  | mk a => exact ⟨a, rfl⟩

/-- The set of fold classes (empty if it were infinite, which it is not). -/
noncomputable def foldSet (β : Pt) (c : Cell β → Bool) : Finset (Cell β) :=
  if h : {q | IsFold β c q}.Finite then h.toFinset else ∅

theorem mem_foldSet {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) (q : Cell β) :
    q ∈ foldSet β c ↔ IsFold β c q := by
  have hf := foldClasses_finite hβ c
  unfold foldSet
  rw [dite_eq_left hf, Set.Finite.mem_toFinset]
  rfl

theorem foldCount_eq {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) :
    foldCount β c = (foldSet β c).card := by
  have hf := foldClasses_finite hβ c
  unfold foldCount foldSet
  rw [dite_eq_left hf, Set.ncard_eq_toFinset_card _ hf]

/-- The end classes of an edge class (computed from a chosen representative). -/
noncomputable def endsE (β : Pt) (q : Cell β) : VCell β × VCell β :=
  if h : ∃ e : EIdx, cls β (edgeSet e) = q then (vcls β (edgeA h.choose), vcls β (edgeB h.choose))
  else (vcls β 0, vcls β 0)

theorem endsE_cls (β : Pt) (e : EIdx) :
    endsE β (cls β (edgeSet e)) = (vcls β (edgeA e), vcls β (edgeB e)) ∨
    endsE β (cls β (edgeSet e)) = (vcls β (edgeB e), vcls β (edgeA e)) := by
  have hex : ∃ e' : EIdx, cls β (edgeSet e') = cls β (edgeSet e) := ⟨e, rfl⟩
  unfold endsE
  rw [dite_eq_left hex]
  obtain ⟨g, hg, hge⟩ := (cls_eq_iff β _ _).mp hex.choose_spec
  set e' := hex.choose
  have hset : (({edgeA e, edgeB e} : Finset Pt) : Set Pt) =
      {gact g (edgeA e'), gact g (edgeB e')} := by
    have := congrArg (fun s : Finset Pt => (s : Set Pt)) hge
    simpa [edgeSet, Finset.image_insert, Finset.image_singleton, Finset.coe_pair] using this
  rw [Finset.coe_pair, Set.pair_eq_pair_iff] at hset
  rcases hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h1, h2, vcls_gact hg, vcls_gact hg]
  · right
    rw [h1, h2, vcls_gact hg, vcls_gact hg]

end Schwartz
