import conjectures.schwartz_eisenstein_isoperimetric.Graph

/-!
# Every vertex of the fold graph has even degree (Lemma 1 of `PROOF.md`)

At a vertex `[p]`, `p` not a cone lift, the fold classes with an end at `[p]` are the
classes of the fold edges among the six edges at `p`, all different, and there is no loop;
`good6` makes their number even. At a cone lift the six edges fall into two classes, both
folds: degree `2`.
-/

namespace Schwartz

attribute [local instance] Classical.propDecidable

/-- An even number of the six edges round a vertex are folds, for any colouring. -/
theorem even_folds6 (col : Fin 6 → Bool) :
    Even ((Finset.univ.filter (fun i : Fin 6 => col (i - 1) ≠ col i)).card) := by
  revert col
  decide

/-- The two ends of a fold class are different vertices (no loops). -/
theorem degree_ends_ne {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} {q : Cell β}
    (hq : q ∈ foldSet β c) : (endsE β q).1 ≠ (endsE β q).2 := by
  rw [mem_foldSet hβ, isFold_iff] at hq
  obtain ⟨e, rfl, -⟩ := hq
  have hne : vcls β (edgeA e) ≠ vcls β (edgeB e) := by
    rw [Ne, vcls_eq_iff_cls]; exact cls_ends_ne e
  rcases endsE_cls β e with h | h <;> rw [h]
  · exact hne
  · exact fun h' => hne h'.symm

/-- The fold classes with an end at `[p]` are the classes of the fold edges at `p`. -/
theorem degree_filter_eq {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) (p : Pt) :
    (foldSet β c).filter (fun q => (endsE β q).1 = vcls β p ∨ (endsE β q).2 = vcls β p) =
      (Finset.univ.filter (fun i : Fin 6 => foldE β c (edgeAround p i))).image
        (fun i => cls β (edgeSet (edgeAround p i))) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hq, hv⟩
    have hq' := hq
    rw [mem_foldSet hβ, isFold_iff] at hq'
    obtain ⟨e, rfl, he⟩ := hq'
    have h2 : cls β {edgeA e} = cls β {p} ∨ cls β {edgeB e} = cls β {p} := by
      rw [← vcls_eq_iff_cls, ← vcls_eq_iff_cls]
      rcases endsE_cls β e with h | h <;> rw [h] at hv <;> tauto
    obtain ⟨i, hi⟩ := edge_at_vertex e p h2
    exact ⟨i, (foldE_of_cls_eq c hi).1 he, hi.symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(mem_foldSet hβ c _).2 ((isFold_iff β c _).2 ⟨_, rfl, hi⟩), ?_⟩
    rcases endsE_cls β (edgeAround p i) with h | h <;> rw [h] <;>
      rcases edgeAround_ends p i with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> simp

theorem deg_even {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) (v : VCell β) :
    Even (mdeg (foldSet β c) (endsE β) v) := by
  obtain ⟨p, rfl⟩ := vcls_surj β v
  have hmdeg : mdeg (foldSet β c) (endsE β) (vcls β p) =
      ((foldSet β c).filter
        (fun q => (endsE β q).1 = vcls β p ∨ (endsE β q).2 = vcls β p)).card := by
    unfold mdeg
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro q hq h1 h2
    exact degree_ends_ne hβ hq (h1.trans h2.symm)
  rw [hmdeg, degree_filter_eq hβ c p]
  by_cases hp : IsCone β p
  · have hI : (Finset.univ.filter (fun i : Fin 6 => foldE β c (edgeAround p i))) =
        Finset.univ := by
      ext i; simp [cone_folds hβ hc hp i]
    rw [hI]
    have h01 : cls β (edgeSet (edgeAround p 0)) ≠ cls β (edgeSet (edgeAround p 1)) := by
      rw [Ne, cls_edgeAround_eq hβ]
      simp
    have himg : Finset.univ.image (fun i : Fin 6 => cls β (edgeSet (edgeAround p i))) =
        {cls β (edgeSet (edgeAround p 0)), cls β (edgeSet (edgeAround p 1))} := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        rw [cls_edgeAround_eq hβ, cls_edgeAround_eq hβ]
        fin_cases i <;> simp [hp]
      · rintro (rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    rw [himg, Finset.card_pair_eq_two_iff.2 h01]
    exact even_two
  · rw [Finset.card_image_of_injective _ ?_]
    · have := even_folds6 (colAround β c p)
      convert this using 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact foldE_around β c p i
    · intro i j hij
      rcases (cls_edgeAround_eq hβ p i j).1 hij with h | ⟨h, -⟩
      · exact h
      · exact absurd h hp

end Schwartz
