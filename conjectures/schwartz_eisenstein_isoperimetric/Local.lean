import conjectures.schwartz_eisenstein_isoperimetric.Orbit

/-!
# The good-colouring rule read in the plane (Lemma 1 of `PROOF.md`)

`colAround β c p i` is the colour of the `i`-th face round `p`. A good colouring has, round
every lattice point, 0, 3 or 6 black faces among the six (`good6`); at a cone lift the
colours alternate. `foldE β c e`: the plane edge `e` separates faces of different colours.
-/

namespace Schwartz

/-- The plane edge `e` is a fold of the colouring `c`. -/
def foldE (β : Pt) (c : Cell β → Bool) (e : EIdx) : Prop :=
  c (cls β (faceSet (upOf e))) ≠ c (cls β (faceSet (downOf e)))

/-- The colours of the six faces round `p`. -/
def colAround (β : Pt) (c : Cell β → Bool) (p : Pt) (i : Fin 6) : Bool :=
  c (cls β (faceSet (faceAround p i)))

/-- The number of black faces among six is `0`, `3` or `6`. -/
def good6 (col : Fin 6 → Bool) : Prop :=
  (Finset.univ.filter (fun i => col i = true)).card % 3 = 0

theorem facesAt_eq (β p : Pt) :
    facesAt β p = Set.range (fun i => cls β (faceSet (faceAround p i))) := by
  ext q
  simp only [facesAt, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    obtain ⟨f, rfl⟩ := (isFace_iff s).1 hs
    obtain ⟨i, rfl⟩ := (mem_faceSet_iff p f).1 hp
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, isFace_faceSet _, mem_faceAround p i, rfl⟩

/-! ## Helpers for `good6_around` and `cone_alt` -/

/-- The faces of colour `x` round `p` are the classes of the faces round `p` of colour `x`. -/
theorem local_facesAt_inter {β : Pt} (c : Cell β → Bool) (p : Pt) (x : Bool) :
    facesAt β p ∩ {q | c q = x} =
      (fun i => cls β (faceSet (faceAround p i))) '' {i | colAround β c p i = x} := by
  rw [facesAt_eq]
  ext q
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Set.mem_image, colAround]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨⟨i, rfl⟩, h⟩

/-- Away from cone lifts the six face classes round `p` are distinct, so the count of
faces of colour `x` round `[p]` is the count among the six. -/
theorem local_ncard_noncone {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) {p : Pt}
    (hp : ¬ IsCone β p) (x : Bool) :
    (facesAt β p ∩ {q | c q = x}).ncard =
      (Finset.univ.filter (fun i => colAround β c p i = x)).card := by
  rw [local_facesAt_inter, Set.ncard_image_of_injective, ← Set.ncard_coe_finset,
    Finset.coe_filter_univ]
  intro i j hij
  have := (cls_faceAround_eq hβ p i j).1 hij
  tauto

theorem local_card_tf (col : Fin 6 → Bool) :
    (Finset.univ.filter (fun i => col i = true)).card +
      (Finset.univ.filter (fun i => col i = false)).card = 6 := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin 6 => col i = true)
  simpa using this

/-- Six alternating colours: exactly three are black. -/
theorem local_good6_of_alt (col : Fin 6 → Bool) (h : ∀ i, col i ≠ col (i + 1)) :
    good6 col := by
  have h0 : col 0 ≠ col 1 := h 0
  have h1 : col 1 ≠ col 2 := h 1
  have h2 : col 2 ≠ col 3 := h 2
  have h3 : col 3 ≠ col 4 := h 3
  have h4 : col 4 ≠ col 5 := h 4
  have e : col = ![col 0, col 1, col 2, col 3, col 4, col 5] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  unfold good6
  clear e h
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  revert h0 h1 h2 h3 h4
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> decide

theorem local_parity_cover :
    ∀ i j : Fin 6, j.val % 2 = i.val % 2 ∨ j.val % 2 = (i + 1).val % 2 := by
  decide

theorem local_parity_succ : ∀ i : Fin 6, i ≠ i + 1 ∧ i.val % 2 ≠ (i + 1).val % 2 := by
  decide

/-- At a cone lift the faces round `[p]` are the classes of two consecutive faces. -/
theorem local_facesAt_pair {β : Pt} (hβ : β ≠ 0) {p : Pt} (hp : IsCone β p) (i : Fin 6) :
    facesAt β p =
      {cls β (faceSet (faceAround p i)), cls β (faceSet (faceAround p (i + 1)))} := by
  rw [facesAt_eq]
  ext q
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    rcases local_parity_cover i j with h | h
    · exact Or.inl ((cls_faceAround_eq hβ p j i).2 (Or.inr ⟨hp, h⟩))
    · exact Or.inr ((cls_faceAround_eq hβ p j (i + 1)).2 (Or.inr ⟨hp, h⟩))
  · rintro (rfl | rfl)
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, rfl⟩

/-- Two distinct cells of the same colour violate the mod-3 rule (`2 ≢ 0`). -/
theorem local_pair_contra {γ : Type*} (c : γ → Bool) {a b : γ} (hab : a ≠ b)
    (heq : c a = c b)
    (hG : ((({a, b} : Set γ) ∩ {q | c q = true}).ncard : ℤ) ≡
      ((({a, b} : Set γ) ∩ {q | c q = false}).ncard : ℤ) [ZMOD 3]) : False := by
  cases ha : c a
  · have e1 : ({a, b} : Set γ) ∩ {q | c q = true} = ∅ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) <;> simp_all
    have e2 : ({a, b} : Set γ) ∩ {q | c q = false} = {a, b} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> simp_all
    rw [e1, e2, Set.ncard_empty, Set.ncard_pair hab] at hG
    exact absurd hG (by decide)
  · have e1 : ({a, b} : Set γ) ∩ {q | c q = false} = ∅ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) <;> simp_all
    have e2 : ({a, b} : Set γ) ∩ {q | c q = true} = {a, b} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> simp_all
    rw [e1, e2, Set.ncard_empty, Set.ncard_pair hab] at hG
    exact absurd hG (by decide)

theorem local_cone_alt {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) {p : Pt}
    (hp : IsCone β p) (i : Fin 6) : colAround β c p i ≠ colAround β c p (i + 1) := by
  intro heq
  have hne : cls β (faceSet (faceAround p i)) ≠ cls β (faceSet (faceAround p (i + 1))) := by
    rw [Ne, cls_faceAround_eq hβ]
    have := local_parity_succ i
    tauto
  have hG := hc p
  rw [local_facesAt_pair hβ hp i] at hG
  exact local_pair_contra c hne heq hG

theorem good6_around {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) (p : Pt) :
    good6 (colAround β c p) := by
  by_cases hp : IsCone β p
  · exact local_good6_of_alt _ (local_cone_alt hβ hc hp)
  · have hG := hc p
    rw [local_ncard_noncone hβ c hp true, local_ncard_noncone hβ c hp false] at hG
    have hsum := local_card_tf (colAround β c p)
    unfold good6
    unfold Int.ModEq at hG
    omega

/-- At a cone lift the two face classes have different colours, so the colours alternate. -/
theorem cone_alt {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) {p : Pt}
    (hp : IsCone β p) (i : Fin 6) : colAround β c p i ≠ colAround β c p (i + 1) :=
  local_cone_alt hβ hc hp i

theorem foldE_around (β : Pt) (c : Cell β → Bool) (p : Pt) (i : Fin 6) :
    foldE β c (edgeAround p i) ↔ colAround β c p (i - 1) ≠ colAround β c p i := by
  unfold foldE colAround
  rcases sides_edgeAround p i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact ne_comm

theorem foldE_gE {β : Pt} (c : Cell β → Bool) {g : GE} (hg : InG β g) (e : EIdx) :
    foldE β c (gE g e) ↔ foldE β c e := by
  unfold foldE
  rw [upOf_gE, downOf_gE, cls_faceSet_gF hg, cls_faceSet_gF hg]

/-- All six edges at a cone lift are folds. -/
theorem cone_folds {β : Pt} (hβ : β ≠ 0) {c : Cell β → Bool} (hc : Good β c) {p : Pt}
    (hp : IsCone β p) (i : Fin 6) : foldE β c (edgeAround p i) := by
  rw [foldE_around]
  have := cone_alt hβ hc hp (i - 1)
  rwa [sub_add_cancel] at this

/-- Fold classes of `𝒯(β)` are the classes of plane fold edges. -/
theorem isFold_iff (β : Pt) (c : Cell β → Bool) (q : Cell β) :
    IsFold β c q ↔ ∃ e : EIdx, cls β (edgeSet e) = q ∧ foldE β c e := by
  constructor
  · rintro ⟨e, s, s', he, hs, hs', hes, hes', hss', rfl, hc⟩
    obtain ⟨e0, rfl⟩ := (isEdge_iff e).1 he
    obtain ⟨f, rfl⟩ := (isFace_iff s).1 hs
    obtain ⟨f', rfl⟩ := (isFace_iff s').1 hs'
    refine ⟨e0, rfl, ?_⟩
    unfold foldE
    rcases (edge_sub_face_iff e0 f).1 hes with rfl | rfl <;>
      rcases (edge_sub_face_iff e0 f').1 hes' with rfl | rfl
    · exact absurd rfl hss'
    · exact hc
    · exact fun h => hc h.symm
    · exact absurd rfl hss'
  · rintro ⟨e0, rfl, hf⟩
    refine ⟨edgeSet e0, faceSet (upOf e0), faceSet (downOf e0), isEdge_edgeSet e0,
      isFace_faceSet _, isFace_faceSet _, (edge_sub_face_iff _ _).2 (Or.inl rfl),
      (edge_sub_face_iff _ _).2 (Or.inr rfl), ?_, rfl, hf⟩
    intro h
    exact upOf_ne_downOf e0 (faceSet_injective h)

/-- Two plane edges in the same class are both folds or both not. -/
theorem foldE_of_cls_eq {β : Pt} (c : Cell β → Bool) {e e' : EIdx}
    (h : cls β (edgeSet e) = cls β (edgeSet e')) : foldE β c e ↔ foldE β c e' := by
  obtain ⟨g, hg, hge⟩ := (cls_eq_iff β _ _).1 h
  rw [← edgeSet_gE] at hge
  rw [edgeSet_injective hge]
  exact (foldE_gE c hg e).symm

end Schwartz
