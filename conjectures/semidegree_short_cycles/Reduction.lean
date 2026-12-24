import conjectures.semidegree_short_cycles.Basic

/-! From a counterexample to the vertex statement to an inequality for all sets. -/

namespace KN

section process
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every vertex violates the claim. -/
def Fails (G : V → Finset V) (j : ℕ) : Prop :=
  ∀ v, ((pw G (j + 1) v).card : ℤ) - 1 < (j + 1) * (((G v).card : ℤ) - 1)

def arcs (G : V → Finset V) : ℕ := ∑ v, (G v).card

omit [Fintype V] in
theorem pw_le {G G' : V → Finset V} (h : ∀ v, G' v ⊆ G v) (s : ℕ) (v : V) :
    pw G' s v ⊆ pw G s v := by
  induction s with
  | zero => simp [pw]
  | succ s ih =>
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_im.1 hy
    exact mem_im.2 ⟨x, ih hx, h x hy⟩

/-- Delete the arcs from `S` to `D`. -/
def del (G : V → Finset V) (S D : Finset V) (v : V) : Finset V := if v ∈ S then G v \ D else G v

omit [Fintype V] in
theorem del_sub (G : V → Finset V) (S D : Finset V) (v : V) : del G S D v ⊆ G v := by
  unfold del; split_ifs
  · exact Finset.sdiff_subset
  · exact subset_rfl

omit [Fintype V] in
/-- After the deletion, what `v ∈ S` reaches is in `S` or reached from `T`. -/
theorem del_ball {G : V → Finset V} (hG : ∀ v, v ∈ G v) {S T : Finset V} {v : V} (hv : v ∈ S)
    (s : ℕ) : pw (del G S ((im G S \ S) \ T)) (s + 1) v ⊆ S ∪ im (pw G s) T := by
  have key : ∀ x ∈ S, ∀ y ∈ del G S ((im G S \ S) \ T) x, y ∈ S ∪ T := by
    intro x hx y hy
    simp only [del, hx, ite_true, Finset.mem_sdiff, not_and, not_not] at hy
    by_cases hyS : y ∈ S
    · exact Finset.mem_union_left _ hyS
    · exact Finset.mem_union_right _ (hy.2 ⟨mem_im.2 ⟨x, hx, hy.1⟩, hyS⟩)
  induction s with
  | zero =>
    intro y hy
    rw [pw_one] at hy
    rw [im_pw_zero]
    exact key v hv y hy
  | succ s ih =>
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_im.1 hy
    rcases Finset.mem_union.1 (ih hx) with hx | hx
    · rcases Finset.mem_union.1 (key x hx y hy) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (subset_im_pw hG _ _ h)
    · refine Finset.mem_union_right _ ?_
      rw [← im_im_pw]
      exact mem_im.2 ⟨x, hx, del_sub _ _ _ _ hy⟩

omit [Fintype V] in
theorem im_pw_sub (G : V → Finset V) (hG : ∀ v, v ∈ G v) (S : Finset V) (s : ℕ) :
    im (pw G s) S ⊆ S ∪ im (pw G s) (im G S \ S) := by
  induction s with
  | zero => rw [im_pw_zero]; exact Finset.subset_union_left
  | succ s ih =>
    intro y hy
    rw [← im_im_pw] at hy
    obtain ⟨x, hx, hy⟩ := mem_im.1 hy
    rcases Finset.mem_union.1 (ih hx) with hx | hx
    · by_cases hyS : y ∈ S
      · exact Finset.mem_union_left _ hyS
      · exact Finset.mem_union_right _
          (subset_im_pw hG _ _ (Finset.mem_sdiff.2 ⟨mem_im.2 ⟨x, hx, hy⟩, hyS⟩))
    · refine Finset.mem_union_right _ ?_
      rw [← im_im_pw]
      exact mem_im.2 ⟨x, hx, hy⟩

/-- The count `g(T)`. -/
def g (G : V → Finset V) (j : ℕ) (S T : Finset V) : ℤ := ((im (pw G j) T \ (S ∪ T)).card : ℤ)

/-- One step of the process. -/
theorem step {G : V → Finset V} {j : ℕ} (hG : ∀ v, v ∈ G v) (hF : Fails G j)
    (hmin : ∀ G' : V → Finset V, (∀ v, v ∈ G' v) → (∀ v, G' v ⊆ G v) → arcs G' < arcs G →
      ¬ Fails G' j) {S T : Finset V} (hT : T ⊂ im G S \ S) :
    ∃ Q ⊆ (im G S \ S) \ T, Q.Nonempty ∧ g G j S (T ∪ Q) - g G j S T < j * Q.card := by
  obtain ⟨e, heE, heT⟩ := Finset.exists_of_ssubset hT
  set D := (im G S \ S) \ T with hD
  have heD : e ∈ D := Finset.mem_sdiff.2 ⟨heE, heT⟩
  have hDS : ∀ x ∈ D, x ∉ S := fun x hx => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx).1).2
  have hrefl : ∀ v, v ∈ del G S D v := by
    intro v
    unfold del
    split_ifs with h
    · exact Finset.mem_sdiff.2 ⟨hG v, fun h' => hDS v h' h⟩
    · exact hG v
  have harcs : arcs (del G S D) < arcs G := by
    obtain ⟨x, hx, hxe⟩ := mem_im.1 (Finset.mem_sdiff.1 heE).1
    refine Finset.sum_lt_sum (fun v _ => Finset.card_le_card (del_sub G S D v))
      ⟨x, Finset.mem_univ _, Finset.card_lt_card ⟨del_sub G S D x, fun h => ?_⟩⟩
    have := h hxe
    simp only [del, hx, ite_true, Finset.mem_sdiff] at this
    exact this.2 heD
  have hnot := hmin _ hrefl (del_sub G S D) harcs
  simp only [Fails, not_forall, not_lt] at hnot
  obtain ⟨v, hv⟩ := hnot
  have hFv := hF v
  have hball : (pw (del G S D) (j + 1) v).card ≤ (pw G (j + 1) v).card :=
    Finset.card_le_card (pw_le (del_sub G S D) _ _)
  have hvS : v ∈ S := by
    by_contra h
    simp only [del, h, ite_false] at hv
    have hball' : ((pw (del G S D) (j + 1) v).card : ℤ) ≤ (pw G (j + 1) v).card := by
      exact_mod_cast hball
    linarith
  have hdel : del G S D v = G v \ D := by simp [del, hvS]
  set Q := G v ∩ D with hQ
  have hcardG : ((G v \ D).card : ℤ) = (G v).card - Q.card := by
    have := Finset.card_sdiff_add_card_inter (G v) D
    zify at this
    linarith
  rw [hdel, hcardG] at hv
  have hQne : Q.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hv
    have hball' : ((pw (del G S D) (j + 1) v).card : ℤ) ≤ (pw G (j + 1) v).card := by
      exact_mod_cast hball
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hv
    linarith
  refine ⟨Q, Finset.inter_subset_right, hQne, ?_⟩
  -- what is lost
  have hlost : im (pw G j) Q \ (S ∪ im (pw G j) T) ⊆
      pw G (j + 1) v \ pw (del G S D) (j + 1) v := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
    refine Finset.mem_sdiff.2 ⟨?_, fun h => hy2 (del_ball hG hvS j h)⟩
    obtain ⟨x, hx, hxy⟩ := mem_im.1 hy1
    rw [add_comm, mem_pw_add]
    exact ⟨x, by rw [pw_one]; exact (Finset.mem_inter.1 hx).1, hxy⟩
  have h1 : ((im (pw G j) Q \ (S ∪ im (pw G j) T)).card : ℤ) ≤
      (pw G (j + 1) v).card - (pw (del G S D) (j + 1) v).card := by
    have h := Finset.card_le_card hlost
    have h' := Finset.card_sdiff_add_card_eq_card (pw_le (del_sub G S D) (j + 1) v)
    zify at h h'
    linarith
  -- the change of g
  have hQST : Disjoint Q (S ∪ T) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hxD := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with h | h
    · exact hDS x hxD h
    · exact (Finset.mem_sdiff.1 hxD).2 h
  have h2 : (im (pw G j) (T ∪ Q) \ (S ∪ (T ∪ Q))).card + Q.card ≤
      (im (pw G j) T \ (S ∪ T)).card + (im (pw G j) Q \ (S ∪ im (pw G j) T)).card := by
    have hdis : Disjoint (im (pw G j) (T ∪ Q) \ (S ∪ (T ∪ Q))) Q := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.1 hx).2
        (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
    rw [← Finset.card_union_of_disjoint hdis]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro x hx
    have hx1 : x ∈ im (pw G j) (T ∪ Q) ∧ x ∉ S ∪ T := by
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hx
        refine ⟨a, fun h => b ?_⟩
        rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      · exact ⟨subset_im_pw hG _ _ (Finset.mem_union_right _ hx),
          Finset.disjoint_left.1 hQST hx⟩
    obtain ⟨hx1, hx2⟩ := hx1
    by_cases hxT : x ∈ im (pw G j) T
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxT, hx2⟩)
    · rw [im_union] at hx1
      rcases Finset.mem_union.1 hx1 with h | h
      · exact absurd h hxT
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, fun h' => ?_⟩)
        rcases Finset.mem_union.1 h' with h' | h'
        · exact hx2 (Finset.mem_union_left _ h')
        · exact hxT h'
  zify at h2
  unfold g
  nlinarith

/-- In a counterexample with fewest arcs every `S` with a nonempty boundary satisfies the
strict inequality. -/
theorem sets {G : V → Finset V} {j : ℕ} (hG : ∀ v, v ∈ G v) (hF : Fails G j)
    (hmin : ∀ G' : V → Finset V, (∀ v, v ∈ G' v) → (∀ v, G' v ⊆ G v) → arcs G' < arcs G →
      ¬ Fails G' j) {S : Finset V} (hS : (im G S \ S).Nonempty) :
    ((im (pw G (j + 1)) S).card : ℤ) - (im G S).card < j * (((im G S).card : ℤ) - S.card) := by
  set E := im G S \ S with hE
  have claim : ∀ n : ℕ, ∀ T : Finset V, T ⊂ E → (E \ T).card = n →
      g G j S E - g G j S T < j * (E \ T).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hT hn
      obtain ⟨Q, hQ, hQne, hg⟩ := step hG hF hmin hT
      have hTQ : T ∪ Q ⊆ E := Finset.union_subset hT.1 (hQ.trans Finset.sdiff_subset)
      have hcard : (E \ T).card = (E \ (T ∪ Q)).card + Q.card := by
        have h1 : E \ (T ∪ Q) = (E \ T) \ Q := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
        rw [h1]
        exact (Finset.card_sdiff_add_card_eq_card hQ).symm
      by_cases hEq : T ∪ Q = E
      · rw [hEq] at hg hcard
        simp only [Finset.sdiff_self, Finset.card_empty, zero_add] at hcard
        rw [hcard]
        exact hg
      · have hlt : (E \ (T ∪ Q)).card < n := by
          have := hQne.card_pos
          omega
        have := ih _ hlt (T ∪ Q) (hTQ.ssubset_of_ne hEq) rfl
        rw [hcard]
        push_cast
        nlinarith
  have h0 := claim _ ∅ (Finset.empty_ssubset.2 hS) rfl
  have hg0 : g G j S ∅ = 0 := by simp [g, im]
  rw [hg0, sub_zero, Finset.sdiff_empty] at h0
  have hSG : S ⊆ im G S := fun x hx => mem_im.2 ⟨x, hx, hG x⟩
  have hSE : S ∪ E = im G S := by
    rw [hE, Finset.union_sdiff_of_subset hSG]
  have h1 : im (pw G (j + 1)) S ⊆ im G S ∪ (im (pw G j) E \ (S ∪ E)) := by
    rw [← im_pw_im, ← hSE, im_union]
    intro x hx
    by_cases hx' : x ∈ S ∪ E
    · exact Finset.mem_union_left _ hx'
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, hx'⟩)
      rcases Finset.mem_union.1 hx with h | h
      · rcases Finset.mem_union.1 (im_pw_sub G hG S j h) with h | h
        · exact absurd (Finset.mem_union_left _ h) hx'
        · exact h
      · exact h
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 : E.card + S.card = (im G S).card := Finset.card_sdiff_add_card_eq_card hSG
  unfold g at h0
  zify at h2 h3
  have h4 : ((im G S).card : ℤ) - S.card = E.card := by linarith
  rw [h4]
  linarith

end process

end KN
