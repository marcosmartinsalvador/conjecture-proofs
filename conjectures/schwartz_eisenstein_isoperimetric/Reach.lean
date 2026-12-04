import conjectures.schwartz_eisenstein_isoperimetric.Graph
import conjectures.schwartz_eisenstein_isoperimetric.NoTwo

/-!
# The three cone points lie in one component of the fold graph

Apply `no_two` to `K` = the plane folds whose ends lie in the component of `[0]`: if `[β]`
or `[-β]` were outside it, `K` (or its complement among the folds) would contain exactly two
of the three cone points.
-/

namespace Schwartz

attribute [local instance] Classical.propDecidable

/-- One fold edge is one step of the fold graph. -/
theorem reach_fold_step {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} {e : EIdx}
    (he : foldE β c e) :
    ∃ q ∈ foldSet β c, endsE β q = (vcls β (edgeA e), vcls β (edgeB e)) ∨
      endsE β q = (vcls β (edgeB e), vcls β (edgeA e)) :=
  ⟨cls β (edgeSet e), (mem_foldSet hβ c _).2 ((isFold_iff β c _).2 ⟨e, rfl, he⟩),
    endsE_cls β e⟩

/-- The two ends of a fold edge are both in the component of `[0]` or both not. -/
theorem reach_fold_iff {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} {e : EIdx}
    (he : foldE β c e) :
    MReach (foldSet β c) (endsE β) (vcls β 0) (vcls β (edgeA e)) ↔
      MReach (foldSet β c) (endsE β) (vcls β 0) (vcls β (edgeB e)) := by
  obtain ⟨q, hq, h⟩ := reach_fold_step hβ he
  constructor
  · intro hA
    exact Relation.ReflTransGen.tail hA ⟨q, hq, h⟩
  · intro hB
    exact Relation.ReflTransGen.tail hB ⟨q, hq, h.symm⟩

/-- The set of plane folds whose first end satisfies `P`. -/
def reachK (β : Pt) (c : Cell β → Bool) (P : VCell β → Prop) (e : EIdx) : Prop :=
  foldE β c e ∧ P (vcls β (edgeA e))

section
variable {β : Pt} {c : Cell β → Bool} {P : VCell β → Prop}

theorem reachK_iff_B (hP : ∀ e, foldE β c e → (P (vcls β (edgeA e)) ↔ P (vcls β (edgeB e))))
    {e : EIdx} (he : foldE β c e) : reachK β c P e ↔ P (vcls β (edgeB e)) := by
  unfold reachK
  rw [← hP e he]
  exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

theorem reachK_at (hP : ∀ e, foldE β c e → (P (vcls β (edgeA e)) ↔ P (vcls β (edgeB e))))
    (p : Pt) (i : Fin 6) (hf : foldE β c (edgeAround p i)) :
    reachK β c P (edgeAround p i) ↔ P (vcls β p) := by
  rcases edgeAround_ends p i with ⟨h1, _⟩ | ⟨h1, _⟩
  · unfold reachK
    rw [h1]
    exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
  · rw [reachK_iff_B hP hf, h1]

theorem reachK_inv (hP : ∀ e, foldE β c e → (P (vcls β (edgeA e)) ↔ P (vcls β (edgeB e))))
    (g : GE) (hg : InG β g) (e : EIdx) : reachK β c P (gE g e) ↔ reachK β c P e := by
  by_cases hf : foldE β c e
  · have hf' : foldE β c (gE g e) := (foldE_gE c hg e).2 hf
    have hmem : edgeA (gE g e) ∈ (edgeSet e).image (gact g) := by
      rw [← edgeSet_gE]
      simp [edgeSet]
    rw [Finset.mem_image] at hmem
    obtain ⟨z, hz, hzeq⟩ := hmem
    have hz' : z = edgeA e ∨ z = edgeB e := by simpa [edgeSet] using hz
    unfold reachK
    rw [← hzeq, vcls_gact hg]
    rcases hz' with rfl | rfl
    · exact ⟨fun h => ⟨hf, h.2⟩, fun h => ⟨hf', h.2⟩⟩
    · rw [← hP e hf]
      exact ⟨fun h => ⟨hf, h.2⟩, fun h => ⟨hf', h.2⟩⟩
  · constructor
    · intro h
      exact absurd ((foldE_gE c hg e).1 h.1) hf
    · intro h
      exact absurd h.1 hf

theorem reachK_all (hP : ∀ e, foldE β c e → (P (vcls β (edgeA e)) ↔ P (vcls β (edgeB e))))
    (p : Pt) : (∀ i, foldE β c (edgeAround p i) → reachK β c P (edgeAround p i)) ∨
      (∀ i, ¬ reachK β c P (edgeAround p i)) := by
  by_cases h : P (vcls β p)
  · exact Or.inl fun i hf => (reachK_at hP p i hf).2 h
  · exact Or.inr fun i hK => h ((reachK_at hP p i hK.1).1 hK)

theorem reachK_star (hβ : β ≠ 0) (hc : Good β c)
    (hP : ∀ e, foldE β c e → (P (vcls β (edgeA e)) ↔ P (vcls β (edgeB e))))
    {q : Pt} (hq : IsCone β q) : starK (reachK β c P) q ↔ P (vcls β q) := by
  constructor
  · intro h
    exact (reachK_at hP q 0 (cone_folds hβ hc hq 0)).1 (h 0)
  · intro h i
    exact (reachK_at hP q i (cone_folds hβ hc hq i)).2 h

end

theorem reach_isCone_zero (β : Pt) : IsCone β 0 := ⟨0, (emul_zero β).symm⟩

theorem reach_isCone_self (β : Pt) : IsCone β β := ⟨(1, 0), (emul_one β).symm⟩

theorem reach_isCone_neg (β : Pt) : IsCone β (-β) := by
  refine ⟨-(1, 0), ?_⟩
  rw [emul_neg, emul_one]

theorem reach_cones {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) :
    MReach (foldSet β c) (endsE β) (vcls β 0) (vcls β β) ∧
      MReach (foldSet β c) (endsE β) (vcls β 0) (vcls β (-β)) := by
  set inC : VCell β → Prop := fun v => MReach (foldSet β c) (endsE β) (vcls β 0) v with hinC
  have hP : ∀ e, foldE β c e → (inC (vcls β (edgeA e)) ↔ inC (vcls β (edgeB e))) :=
    fun e he => reach_fold_iff hβ he
  have hQ : ∀ e, foldE β c e → ((¬ inC (vcls β (edgeA e))) ↔ ¬ inC (vcls β (edgeB e))) :=
    fun e he => not_congr (hP e he)
  have h0 : inC (vcls β 0) := Relation.ReflTransGen.refl
  have hK := no_two hβ hc (reachK β c inC) (fun e h => h.1) (reachK_inv hP)
    (reachK_all hP)
  have hK' := no_two hβ hc (reachK β c (fun v => ¬ inC v)) (fun e h => h.1) (reachK_inv hQ)
    (reachK_all hQ)
  rw [reachK_star hβ hc hP (reach_isCone_zero β), reachK_star hβ hc hP (reach_isCone_self β),
    reachK_star hβ hc hP (reach_isCone_neg β)] at hK
  rw [reachK_star hβ hc hQ (reach_isCone_zero β), reachK_star hβ hc hQ (reach_isCone_self β),
    reachK_star hβ hc hQ (reach_isCone_neg β)] at hK'
  obtain ⟨hab, hba, -⟩ := hK
  obtain ⟨-, -, hnn⟩ := hK'
  by_cases ha : inC (vcls β β)
  · exact ⟨ha, hab h0 ha⟩
  · by_cases hb : inC (vcls β (-β))
    · exact ⟨hba h0 hb, hb⟩
    · exact absurd h0 (hnn ha hb)

end Schwartz
