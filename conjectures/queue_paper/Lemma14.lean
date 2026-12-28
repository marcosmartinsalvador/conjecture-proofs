import conjectures.queue_paper.Layout

/-! Lemma 1.4 (Dujmović and Wood): queue layouts of a subdivision give queue layouts of the
original graph. -/

namespace QueuePaper

open SimpleGraph

variable {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}

namespace Subdivision

variable (S : Subdivision G G')

/-- The `i`-th vertex of the path that replaces an edge. -/
def pt {v w : V} (h : G.Adj v w) (i : ℕ) : V' := (S.path h).getVert i

/-- The number of edges of the path that replaces an edge. -/
def len {v w : V} (h : G.Adj v w) : ℕ := (S.path h).length

theorem pt_zero {v w : V} (h : G.Adj v w) : S.pt h 0 = S.emb v := (S.path h).getVert_zero

theorem pt_len {v w : V} (h : G.Adj v w) : S.pt h (S.len h) = S.emb w :=
  (S.path h).getVert_length

theorem len_pos {v w : V} (h : G.Adj v w) : 0 < S.len h := by
  rcases Nat.eq_zero_or_pos (S.len h) with h0 | h0
  · have := Walk.eq_of_length_eq_zero h0
    exact absurd (S.emb_injective this) h.ne
  · exact h0

theorem len_symm {v w : V} (h : G.Adj v w) : S.len h.symm = S.len h := by
  unfold len; rw [S.path_symm, Walk.length_reverse]

theorem pt_symm {v w : V} (h : G.Adj v w) (i : ℕ) : S.pt h.symm i = S.pt h (S.len h - i) := by
  unfold pt len; rw [S.path_symm, Walk.getVert_reverse]

theorem pt_adj {v w : V} (h : G.Adj v w) {i : ℕ} (hi : i < S.len h) :
    G'.Adj (S.pt h i) (S.pt h (i + 1)) := (S.path h).adj_getVert_succ hi

theorem pt_interior {v w : V} (h : G.Adj v w) {i : ℕ} (h0 : 0 < i) (hi : i < S.len h) :
    S.pt h i ∈ interior (S.path h) := by
  have inj := (S.isPath h).getVert_injOn
  refine ⟨Walk.getVert_mem_support _ _, fun he => ?_, fun he => ?_⟩
  · have := inj (x₁ := i) (x₂ := 0) hi.le (Nat.zero_le _)
      (he.trans (S.path h).getVert_zero.symm)
    omega
  · have := inj (x₁ := i) (x₂ := (S.path h).length) hi.le (Set.mem_ofPred.mpr le_rfl)
      (he.trans (S.path h).getVert_length.symm)
    exact absurd this (ne_of_lt hi)

theorem pt_ne {v w v' w' : V} (h : G.Adj v w) (h' : G.Adj v' w') (ne : s(v, w) ≠ s(v', w'))
    {i : ℕ} (h0 : 0 < i) (hi : i < S.len h) (hi' : i < S.len h') : S.pt h i ≠ S.pt h' i := by
  intro he
  exact Set.disjoint_left.mp (S.interior_disjoint h h' ne) (S.pt_interior h h0 hi)
    (he ▸ S.pt_interior h' h0 hi')

end Subdivision

section
variable [LinearOrder V'] {q : ℕ} {col : Sym2 V' → Fin q}

/-- One step along two edges in the same queue that point the same way keeps the order. -/
theorem step_mono (hq : ∀ i, IsQueue (edgeClass G' col i)) {a b a' b' : V'}
    (h : G'.Adj a b) (h' : G'.Adj a' b') (hc : col s(a, b) = col s(a', b'))
    (hd : a < b ↔ a' < b') (lt : a < a') : b ≤ b' := by
  by_contra hb
  rw [not_le] at hb
  have e1 : s(a, b) ∈ edgeClass G' col (col s(a, b)) := ⟨h, rfl⟩
  have e2 : s(a', b') ∈ edgeClass G' col (col s(a, b)) := ⟨h', hc.symm⟩
  by_cases hab : a < b
  · exact hq _ a b a' b' e1 e2 ⟨lt, hd.mp hab, hb⟩
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) h.ne.symm
    exact hq _ b' a' b a (mem_swap e2) (mem_swap e1) ⟨hb, hba, lt⟩

/-- Following two paths whose edges have the same queues and the same directions, the order of
the first ends is kept up to the last ends. -/
theorem path_mono (hq : ∀ i, IsQueue (edgeClass G' col i)) (S : Subdivision G G')
    {v w v' w' : V} (h : G.Adj v w) (h' : G.Adj v' w') (ne : s(v, w) ≠ s(v', w'))
    (hl : S.len h = S.len h')
    (hc : ∀ i < S.len h, col s(S.pt h i, S.pt h (i + 1)) = col s(S.pt h' i, S.pt h' (i + 1)))
    (hd : ∀ i < S.len h, S.pt h i < S.pt h (i + 1) ↔ S.pt h' i < S.pt h' (i + 1))
    (lt : S.emb v < S.emb v') : S.emb w ≤ S.emb w' := by
  have key : ∀ i < S.len h, S.pt h i < S.pt h' i := by
    intro i
    induction i with
    | zero => intro _; rwa [S.pt_zero, S.pt_zero]
    | succ i ih =>
      intro hi
      have le := step_mono hq (S.pt_adj h (i := i) (by omega)) (S.pt_adj h' (i := i) (by omega))
        (hc i (by omega)) (hd i (by omega)) (ih (by omega))
      exact lt_of_le_of_ne le (S.pt_ne h h' ne (by omega) hi (by omega))
  have pos := S.len_pos h
  have le := step_mono hq (S.pt_adj h (i := S.len h - 1) (by omega))
    (S.pt_adj h' (i := S.len h - 1) (by omega)) (hc _ (by omega)) (hd _ (by omega))
    (key _ (by omega))
  rw [show S.len h - 1 + 1 = S.len h by omega, S.pt_len] at le
  rwa [hl, S.pt_len] at le

/-- If every edge of `G` can be oriented and labelled so that the label determines the queues
and directions along its path, then the labels are queues for `G`. -/
theorem queue_of_labels (hq : ∀ i, IsQueue (edgeClass G' col i)) (S : Subdivision G G')
    {κ : Type} [Fintype κ] [Nonempty κ] (lab : ∀ {v w : V}, G.Adj v w → κ → Prop)
    (cover : ∀ {v w : V} (h : G.Adj v w), ∃ c, lab h c ∨ lab h.symm c)
    (same : ∀ {v w v' w' : V} (h : G.Adj v w) (h' : G.Adj v' w') (c : κ), lab h c → lab h' c →
      S.len h = S.len h' ∧ ∀ i < S.len h,
        col s(S.pt h i, S.pt h (i + 1)) = col s(S.pt h' i, S.pt h' (i + 1)) ∧
        (S.pt h i < S.pt h (i + 1) ↔ S.pt h' i < S.pt h' (i + 1))) :
    HasQueueLayout G (Fintype.card κ) := by
  have mono : ∀ {v w v' w' : V} (h : G.Adj v w) (h' : G.Adj v' w') (c : κ), lab h c →
      lab h' c → s(v, w) ≠ s(v', w') → S.emb v < S.emb v' → S.emb w ≤ S.emb w' := by
    intro v w v' w' h h' c l l' ne lt
    obtain ⟨hl, H⟩ := same h h' c l l'
    exact path_mono hq S h h' ne hl (fun i hi => (H i hi).1) (fun i hi => (H i hi).2) lt
  refine HasQueueLayout.of_rel S.emb S.emb_injective
    (fun c a b => ∃ h : G.Adj a b, lab h c ∨ lab h.symm c) ?_ ?_ ?_
  · rintro c a b ⟨h, hl⟩
    exact ⟨h.symm, hl.symm⟩
  · intro a b h
    obtain ⟨c, hc⟩ := cover h
    exact ⟨c, h, hc⟩
  · rintro c a b a' b' ⟨h, hl⟩ ⟨h', hl'⟩ ⟨h1, h2, h3⟩
    have ne : s(a, b) ≠ s(a', b') := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ (h1.trans h2)
    have ne1 : s(a, b) ≠ s(b', a') := by rwa [Sym2.eq_swap (a := b')]
    have ne2 : s(b', a') ≠ s(b, a) := by
      rw [Sym2.eq_swap, Sym2.eq_swap (a := b)]; exact ne.symm
    have ne3 : s(a', b') ≠ s(b, a) := by rw [Sym2.eq_swap (a := b)]; exact ne.symm
    rcases hl with hl | hl <;> rcases hl' with hl' | hl'
    · exact absurd (mono h h' c hl hl' ne h1) (not_le.mpr h3)
    · exact absurd (mono h h'.symm c hl hl' ne1 (h1.trans h2)) (not_le.mpr (h2.trans h3))
    · exact absurd (mono h' h.symm c hl' hl ne3 (h2.trans h3)) (not_le.mpr (h1.trans h2))
    · exact absurd (mono h'.symm h.symm c hl' hl ne2 h3) (not_le.mpr h1)

/-- The general count: words of length at most `t + 1` over the pairs (queue, direction). -/
theorem layout_words (hq : ∀ i, IsQueue (edgeClass G' col i)) (S : Subdivision G G') (t : ℕ)
    (ht : ∀ {v w : V} (h : G.Adj v w), S.len h ≤ t + 1) :
    HasQueueLayout G ((2 * q + 1) ^ (t + 1)) := by
  classical
  let word {v w : V} (h : G.Adj v w) : Fin (t + 1) → Option (Fin q × Bool) := fun i =>
    if i.1 < S.len h then
      some (col s(S.pt h i, S.pt h (i + 1)), decide (S.pt h i < S.pt h (i + 1))) else none
  have := queue_of_labels hq S (κ := Fin (t + 1) → Option (Fin q × Bool))
    (fun h c => word h = c) (fun h => ⟨_, .inl rfl⟩) ?_
  · simpa [mul_comm] using this
  · intro v w v' w' h h' c l l'
    have e : word h = word h' := l.trans l'.symm
    have iff : ∀ i : Fin (t + 1), i.1 < S.len h ↔ i.1 < S.len h' := by
      intro i
      have := congrFun e i
      by_cases h1 : i.1 < S.len h <;> by_cases h2 : i.1 < S.len h' <;> simp [word, h1, h2] at this ⊢
    have hl : S.len h = S.len h' := by
      have a := ht h
      have b := ht h'
      have a' := S.len_pos h
      have b' := S.len_pos h'
      have i1 := (iff ⟨S.len h - 1, by omega⟩).mp (by simp; omega)
      have i2 := (iff ⟨S.len h' - 1, by omega⟩).mpr (by simp; omega)
      simp only at i1 i2
      omega
    refine ⟨hl, fun i hi => ?_⟩
    have a := ht h
    have := congrFun e ⟨i, by omega⟩
    simp only [word, hi, hl ▸ hi, ite_true, Option.some.injEq, Prod.mk.injEq,
      decide_eq_decide] at this
    exact this

/-- At most one subdivision vertex on each edge. The path is read in the direction in which its
two queues are in order. -/
theorem layout_one (hq : ∀ i, IsQueue (edgeClass G' col i)) (hq1 : 1 ≤ q) (S : Subdivision G G')
    (ht : ∀ {v w : V} (h : G.Adj v w), S.len h ≤ 2) :
    HasQueueLayout G (q + (q + 1).choose 2 * 4) := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
  let κ := Fin q ⊕ (Sym2 (Fin q) × (Bool × Bool))
  let c1 {v w : V} (h : G.Adj v w) (i : ℕ) : Fin q := col s(S.pt h i, S.pt h (i + 1))
  let d1 {v w : V} (h : G.Adj v w) (i : ℕ) : Bool := decide (S.pt h i < S.pt h (i + 1))
  let lab {v w : V} (h : G.Adj v w) : κ → Prop
    | .inl c => S.len h = 1 ∧ c = c1 h 0 ∧ d1 h 0 = true
    | .inr c => S.len h = 2 ∧ c1 h 0 ≤ c1 h 1 ∧ c = (s(c1 h 0, c1 h 1), (d1 h 0, d1 h 1))
  have cd : ∀ {v w : V} (h : G.Adj v w) (i : ℕ), i < S.len h →
      c1 h.symm i = c1 h (S.len h - 1 - i) := by
    intro v w h i hi
    simp only [c1, S.pt_symm h]
    rw [Sym2.eq_swap, show S.len h - (i + 1) = S.len h - 1 - i by omega,
      show S.len h - i = S.len h - 1 - i + 1 by omega]
  have := queue_of_labels hq S (κ := κ) lab ?_ ?_
  · simpa [κ, Sym2.card, mul_comm] using this
  · intro v w h
    have h1 := S.len_pos h
    have h2 := ht h
    rcases (by omega : S.len h = 1 ∨ S.len h = 2) with hl | hl
    · refine ⟨.inl (c1 h 0), ?_⟩
      by_cases lt : S.pt h 0 < S.pt h 1
      · exact .inl ⟨hl, rfl, by simp [d1, lt]⟩
      · refine .inr ⟨by rw [S.len_symm h, hl], ?_, ?_⟩
        · rw [cd h 0 (by omega), hl]
        · have ne := (S.pt_adj h (i := 0) (by omega)).ne
          have : S.pt h 1 < S.pt h 0 := lt_of_le_of_ne (not_lt.mp lt) ne.symm
          simpa [d1, S.pt_symm h, hl] using this
    · rcases le_total (c1 h 0) (c1 h 1) with le | le
      · exact ⟨.inr _, .inl ⟨hl, le, rfl⟩⟩
      · refine ⟨.inr _, .inr ⟨by rw [S.len_symm h, hl], ?_, rfl⟩⟩
        rw [cd h 0 (by omega), cd h 1 (by omega), hl]
        exact le
  · rintro v w v' w' h h' (c | c) l l'
    · obtain ⟨l1, l2, l3⟩ := l
      obtain ⟨m1, m2, m3⟩ := l'
      refine ⟨l1.trans m1.symm, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact ⟨l2.symm.trans m2, by simpa [d1] using (l3.trans m3.symm)⟩
    · obtain ⟨l1, l2, rfl⟩ := l
      obtain ⟨m1, m2, m3⟩ := l'
      obtain ⟨m3, m4⟩ := Prod.mk.inj m3
      obtain ⟨m4, m5⟩ := Prod.mk.inj m4
      have hc : c1 h 0 = c1 h' 0 ∧ c1 h 1 = c1 h' 1 := by
        rcases Sym2.eq_iff.mp m3 with e | ⟨e1, e2⟩
        · exact e
        · rw [e1, e2] at l2
          have := le_antisymm l2 m2
          exact ⟨e1.trans this, e2.trans this.symm⟩
      simp only [d1, decide_eq_decide] at m4 m5
      refine ⟨l1.trans m1.symm, fun i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨hc.1, m4⟩
      · exact ⟨hc.2, m5⟩

end

/-- **Lemma 1.4** (Dujmović and Wood). If `G'` is a subdivision of `G` with at most `t ≥ 1`
subdivision vertices on each edge, then `qn(G) ≤ (2 qn(G') + 2)^(2t) / 2 - 1`. -/
theorem lemma_1_4 [Finite V] [Finite V'] (S : Subdivision G G') {t : ℕ} (ht : 1 ≤ t)
    (hS : ∀ {v w : V} (h : G.Adj v w), S.count h ≤ t) :
    (queueNumber G : ℝ) ≤ 1 / 2 * (2 * queueNumber G' + 2) ^ (2 * t) - 1 := by
  have hlen : ∀ {v w : V} (h : G.Adj v w), S.len h ≤ t + 1 := by
    intro v w h
    have := hS h
    unfold Subdivision.count at this
    unfold Subdivision.len
    omega
  obtain ⟨hq1, hq2⟩ := queueNumber_spec G'
  generalize queueNumber G' = q at hq1 hq2 ⊢
  obtain ⟨o, col, hcol⟩ := hq2
  suffices h : 2 * (queueNumber G + 1) ≤ (2 * q + 2) ^ (2 * t) by
    have h' : (2 : ℝ) * (queueNumber G + 1) ≤ (2 * q + 2) ^ (2 * t) := by exact_mod_cast h
    linarith
  rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
  · have h := queueNumber_le (by omega) (layout_one hcol hq1 S hlen)
    have e : (q + 1).choose 2 * 2 = (q + 1) * q := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel]
      · simp
      · simpa using (Nat.even_mul_pred_self (q + 1)).two_dvd
    have : (2 * q + 2) ^ (2 * 1) = 4 * (q + 1) * q + 4 * q + 4 := by ring
    rw [this]
    nlinarith
  · have h := queueNumber_le (Nat.one_le_pow _ _ (by omega)) (layout_words hcol S t hlen)
    have h1 : (2 * q + 1) ^ (t + 1) ≤ (2 * q + 2) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : (2 * q + 2) ^ (t + 1) * 4 ≤ (2 * q + 2) ^ (2 * t) := by
      calc (2 * q + 2) ^ (t + 1) * 4 ≤ (2 * q + 2) ^ (t + 1) * (2 * q + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (2 * q + 2) ^ (t + 1 + 1) := (pow_succ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ (2 * q + 2) ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
    omega

end QueuePaper
