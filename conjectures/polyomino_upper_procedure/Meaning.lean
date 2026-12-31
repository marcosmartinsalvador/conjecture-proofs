import conjectures.polyomino_upper_procedure.Guided
import conjectures.polyomino_upper_procedure.Shapes

/-! What the twigs are, without the condition (*) of page 600. The paper defines them on page 596: the twigs are
the partial spanning trees of polyominoes that the procedure makes, and those with no open cells correspond to
the polyominoes. Both are proved here for the definitions of `Statement.lean`:

* `closed_bij`: the words with no open cells and `n` dead cells correspond one to one to the connected sets of `n`
  cells that contain the root and avoid its L-context;
* `begins`: the words of twigs are exactly the beginnings of those words. -/

namespace KlarnerRivest

structure J (T : Twig) (D : Finset Cell) : Prop where
  sub : ∀ c, c ∈ D ∨ c ∈ T.openCells.map OpenCell.pos → c ∈ T.known
  disj : ∀ a ∈ T.openCells, a.pos ∉ D
  nodup : (T.openCells.map OpenCell.pos).Nodup
  fr : ∀ a ∈ T.openCells, Fr a

theorem new_nodup {a : OpenCell} (h : Fr a) (x : L) : ((newOpen a x).map OpenCell.pos).Nodup := by
  obtain ⟨d1, d2, d3⟩ := fr_ne h
  cases x <;> simp [newOpen]
  · simpa using d2
  · simpa using d3

theorem new_settled {a : OpenCell} (x : L) : ∀ b ∈ newOpen a x, b.pos ∈ settled a x := by
  cases x <;> simp [newOpen, settled]

theorem J_step {a : OpenCell} {q : List OpenCell} {K D : Finset Cell} {x : L} {T' : Twig}
    (h : J ⟨a :: q, K⟩ D) (hs : step ⟨a :: q, K⟩ x = some T') :
    T' = ⟨q ++ newOpen a x, K ∪ settled a x⟩ ∧ (∀ b ∈ newOpen a x, b.pos ∉ K) ∧ J T' (insert a.pos D) := by
  simp only [step] at hs
  split at hs
  · rename_i hn
    have e : T' = ⟨q ++ newOpen a x, K ∪ settled a x⟩ := (Option.some.inj hs).symm
    subst e
    have hnd := h.nodup
    simp only [List.map_cons, List.nodup_cons] at hnd
    have haK : a.pos ∈ K := h.sub _ (Or.inr (by simp))
    have hqK : ∀ b ∈ q, b.pos ∈ K := fun b hb => h.sub _ (Or.inr (by simp; right; exact ⟨b, hb, rfl⟩))
    refine ⟨rfl, hn, ?_, ?_, ?_, ?_⟩
    · rintro c (hc | hc)
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · exact Finset.mem_union_left _ haK
        · exact Finset.mem_union_left _ (h.sub c (Or.inl hc))
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
        rcases List.mem_append.1 hb with hb | hb
        · exact Finset.mem_union_left _ (hqK b hb)
        · exact Finset.mem_union_right _ (new_settled x b hb)
    · intro b hb
      rw [Finset.mem_insert, not_or]
      rcases List.mem_append.1 hb with hb | hb
      · exact ⟨fun e => hnd.1 (e ▸ List.mem_map_of_mem hb), h.disj b (by simp [hb])⟩
      · exact ⟨fun e => hn b hb (e ▸ haK), fun e => hn b hb (h.sub _ (Or.inl e))⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd.2, new_nodup (h.fr a (by simp)) x, ?_⟩
      intro c hc d hd e
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hd
      exact hn b' hb' (e ▸ hqK b hb)
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h.fr b (by simp [hb])
      · exact fr_new (h.fr a (by simp)) hb
  · exact absurd hs (by simp)

theorem run_cons' {T : Twig} {x : L} {w : List L} {S : Twig} (h : run T (x :: w) = some S) :
    ∃ T' a q, T.openCells = a :: q ∧ step T x = some T' ∧ run T' w = some S := by
  unfold run at h
  rw [List.foldlM_cons] at h
  cases hs : step T x with
  | none => rw [hs] at h; simp at h
  | some T' =>
    rw [hs] at h
    rcases T with ⟨_ | ⟨a, q⟩, K⟩
    · simp [step] at hs
    · exact ⟨T', a, q, rfl, rfl, h⟩

/-- At the end the dead cells are the ones that were dead or open, and cells that were not known. -/
theorem truth : ∀ (w : List L) (T : Twig) (D K' : Finset Cell), J T D → run T w = some ⟨[], K'⟩ →
    (∀ c, c ∈ D ∨ c ∈ T.openCells.map OpenCell.pos → c ∈ deadAfter T D w) ∧
    (∀ c ∈ T.known, c ∈ deadAfter T D w → c ∈ D ∨ c ∈ T.openCells.map OpenCell.pos) ∧
    (deadAfter T D w).card = D.card + w.length := by
  intro w
  induction w with
  | nil =>
    intro T D K' h hr
    have : T = ⟨[], K'⟩ := Option.some.inj hr
    subst this
    simp [deadAfter]
  | cons x w ih =>
    intro T D K' h hr
    obtain ⟨T', a, q, e, hs, hr'⟩ := run_cons' hr
    obtain ⟨_, K⟩ := T
    simp only at e; subst e
    obtain ⟨e, hn, hJ⟩ := J_step h hs
    obtain ⟨i1, i2, i3⟩ := ih T' _ K' hJ hr'
    have ed : deadAfter ⟨a :: q, K⟩ D (x :: w) = deadAfter T' (insert a.pos D) w := by
      simp only [deadAfter, hs]
    rw [ed]
    subst e
    refine ⟨?_, ?_, ?_⟩
    · rintro c (hc | hc)
      · exact i1 c (Or.inl (Finset.mem_insert_of_mem hc))
      · simp only [List.map_cons, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact i1 _ (Or.inl (Finset.mem_insert_self _ _))
        · exact i1 c (Or.inr (by rw [List.map_append]; exact List.mem_append_left _ hc))
    · intro c hc hX
      rcases i2 c (Finset.mem_union_left _ hc) hX with h1 | h1
      · rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact Or.inr (by simp)
        · exact Or.inl h1
      · rw [List.map_append] at h1
        rcases List.mem_append.1 h1 with h1 | h1
        · exact Or.inr (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h1)
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1
          exact absurd hc (hn b hb)
    · rw [i3, Finset.card_insert_of_notMem (h.disj a (by simp)), List.length_cons]; omega

theorem fr_adj {a : OpenCell} (h : Fr a) : Adj a.pos (a.pos + a.dir) ∧ Adj a.pos (a.pos - a.side) ∧
    Adj (a.pos + a.dir) (a.pos + a.dir - a.side) := by
  obtain ⟨p, d, s⟩ := a
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h1 with h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 <;> simp only at h1 h2 h3 <;> subst h1 <;> subst h2 <;>
    simp at h3 <;> simp [Adj]

theorem truth_conn (r : Cell) : ∀ (w : List L) (T : Twig) (D K' X : Finset Cell), J T D →
    run T w = some ⟨[], K'⟩ → deadAfter T D w = X →
    (∀ c, c ∈ D ∨ c ∈ T.openCells.map OpenCell.pos → Reach X r c) → ∀ c ∈ X, Reach X r c := by
  intro w
  induction w with
  | nil =>
    intro T D K' X _ _ e h c hc
    have e' : D = X := e
    exact h c (Or.inl (by rw [e']; exact hc))
  | cons x w ih =>
    intro T D K' X h hr eX hR
    obtain ⟨T', a, q, e, hs, hr'⟩ := run_cons' hr
    obtain ⟨_, K⟩ := T
    simp only at e; subst e
    obtain ⟨e, hn, hJ⟩ := J_step h hs
    have ed : deadAfter ⟨a :: q, K⟩ D (x :: w) = deadAfter T' (insert a.pos D) w := by
      simp only [deadAfter, hs]
    rw [ed] at eX
    refine ih T' _ K' X hJ hr' eX ?_
    have hin := (truth w T' _ K' hJ hr').1
    rw [eX] at hin
    subst e
    have ha : Reach X r a.pos := hR _ (Or.inr (by simp))
    obtain ⟨a1, a2, a3⟩ := fr_adj (h.fr a (by simp))
    rintro c (hc | hc)
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ha
      · exact hR c (Or.inl hc)
    · rw [List.map_append] at hc hin
      rcases List.mem_append.1 hc with hc' | hc'
      · exact hR c (Or.inr (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hc'))
      · have hX : ∀ c ∈ (newOpen a x).map OpenCell.pos, c ∈ X := fun c hc =>
          hin c (Or.inr (List.mem_append_right _ hc))
        cases x <;> simp only [newOpen, List.map_cons, List.map_nil, List.not_mem_nil, List.mem_cons,
          or_false, forall_eq_or_imp, forall_eq] at hc' hX
        · subst hc'; exact .tail ha ⟨a1, hX⟩
        · rcases hc' with rfl | rfl
          · exact .tail ha ⟨a1, hX.1⟩
          · exact .tail (.tail ha ⟨a1, hX.1⟩) ⟨a3, hX.2⟩
        · subst hc'; exact .tail ha ⟨a2, hX⟩
        · rcases hc' with rfl | rfl
          · exact .tail ha ⟨a2, hX.1⟩
          · exact .tail ha ⟨a1, hX.2⟩

/-- The dead cells at the end determine the word. -/
theorem truth_inj : ∀ (w w' : List L) (T : Twig) (D K' K'' : Finset Cell), J T D →
    run T w = some ⟨[], K'⟩ → run T w' = some ⟨[], K''⟩ → deadAfter T D w = deadAfter T D w' → w = w' := by
  intro w
  induction w with
  | nil =>
    intro w' T D K' K'' _ h1 h2 _
    have : T = ⟨[], K'⟩ := Option.some.inj h1
    subst this
    rcases w' with _ | ⟨x, w'⟩
    · rfl
    · obtain ⟨T', a, q, e, -⟩ := run_cons' h2; simp at e
  | cons x w ih =>
    intro w' T D K' K'' h h1 h2 e
    obtain ⟨T1, a, q, eT, hs, hr⟩ := run_cons' h1
    obtain ⟨_, K⟩ := T
    simp only at eT; subst eT
    rcases w' with _ | ⟨x', w'⟩
    · have := Option.some.inj h2; simp at this
    obtain ⟨T2, a', q', eT, hs', hr'⟩ := run_cons' h2
    simp only [List.cons.injEq] at eT
    obtain ⟨rfl, rfl⟩ := eT
    obtain ⟨e1, n1, J1⟩ := J_step h hs
    obtain ⟨e2, n2, J2⟩ := J_step h hs'
    have d1 : deadAfter ⟨a :: q, K⟩ D (x :: w) = deadAfter T1 (insert a.pos D) w := by simp only [deadAfter, hs]
    have d2 : deadAfter ⟨a :: q, K⟩ D (x' :: w') = deadAfter T2 (insert a.pos D) w' := by simp only [deadAfter, hs']
    have t1 := truth w T1 _ K' J1 hr
    have t2 := truth w' T2 _ K'' J2 hr'
    rw [d1, d2] at e
    -- which cells next to `a` are new cells of the polyomino
    have key : ∀ (y : L) (T3 : Twig) (v : List L), T3 = ⟨q ++ newOpen a y, K ∪ settled a y⟩ →
        (∀ b ∈ newOpen a y, b.pos ∉ K) →
        (∀ c, c ∈ insert a.pos D ∨ c ∈ T3.openCells.map OpenCell.pos → c ∈ deadAfter T3 (insert a.pos D) v) →
        (∀ c ∈ T3.known, c ∈ deadAfter T3 (insert a.pos D) v → c ∈ insert a.pos D ∨ c ∈ T3.openCells.map OpenCell.pos) →
        ∀ c ∈ settled a y, (c ∈ deadAfter T3 (insert a.pos D) v ∧ c ∉ K) ↔ c ∈ (newOpen a y).map OpenCell.pos := by
      intro y T3 v e3 hn h3 h4 c hc
      subst e3
      constructor
      · rintro ⟨h5, h6⟩
        rcases h4 c (Finset.mem_union_right _ hc) h5 with h7 | h7
        · rcases Finset.mem_insert.1 h7 with rfl | h7
          · exact absurd (h.sub _ (Or.inr (by simp))) h6
          · exact absurd (h.sub _ (Or.inl h7)) h6
        · rw [List.map_append] at h7
          rcases List.mem_append.1 h7 with h7 | h7
          · exact absurd (h.sub _ (Or.inr (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h7))) h6
          · exact h7
      · intro h5
        refine ⟨h3 c (Or.inr (by rw [List.map_append]; exact List.mem_append_right _ h5)), ?_⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h5
        exact hn b hb
    have k1 := key x T1 w e1 n1 t1.1 t1.2.1
    have k2 := key x' T2 w' e2 n2 t2.1 t2.2.1
    rw [← e] at k2
    obtain ⟨f1, f2, f3⟩ := fr_ne (h.fr a (by simp))
    have f4 : a.pos - a.side ≠ a.pos + a.dir - a.side := by
      intro h5
      have h6 : a.pos + a.dir = a.pos := by
        have := congrArg (· + a.side) h5; simp only [sub_add_cancel] at this; exact this.symm
      have := (fr_adj (h.fr a (by simp))).1
      rw [h6] at this; simp [Adj] at this
    have y1 := k1 (a.pos + a.dir) (by cases x <;> simp [settled])
    have y2 := k2 (a.pos + a.dir) (by cases x' <;> simp [settled])
    have w1 := k1 (a.pos - a.side) (by cases x <;> simp [settled])
    have w2 := k2 (a.pos - a.side) (by cases x' <;> simp [settled])
    rw [y1] at y2
    rw [w1] at w2
    have hx : x = x' := by
      cases x <;> cases x' <;> simp only [newOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, f1, f2, f3, f4, f3.symm, f1.symm, true_or, or_true, false_or, iff_true, iff_false, not_true] at y2 w2 <;>
        first
        | rfl
        | (exfalso
           have z1 := k1 (a.pos + a.dir - a.side) (by simp [settled])
           have z2 := k2 (a.pos + a.dir - a.side) (by simp [settled])
           rw [z1] at z2
           simp only [newOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
             f2.symm, or_true, iff_true, iff_false, not_true, true_iff, false_iff] at z2)
    subst hx
    have : T1 = T2 := by rw [e1, e2]
    subst this
    rw [ih w' T1 _ K' K'' J1 hr hr' e]

theorem J_start : J start ∅ := by
  constructor
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start, Fr, Unit4]

/-- **Twigs with no open cells are the polyominoes** with a root whose L-context is empty. -/
theorem closed_bij (n : ℕ) : Set.BijOn (deadAfter start ∅) {w | HasOpen w 0 ∧ w.length = n}
    {X | Rooted X ∧ X.card = n} := by
  have run_of : ∀ w, HasOpen w 0 → ∃ K', run start w = some ⟨[], K'⟩ := by
    rintro w ⟨⟨q, K'⟩, h1, h2⟩
    have : q = [] := List.length_eq_zero_iff.1 h2
    subst this; exact ⟨K', h1⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro w ⟨hw, hl⟩
    obtain ⟨K', hr⟩ := run_of w hw
    obtain ⟨h1, h2, h3⟩ := truth w start ∅ K' J_start hr
    have h0 : ((0, 0) : Cell) ∈ deadAfter start ∅ w := h1 _ (Or.inr (by simp [start]))
    refine ⟨⟨connected_of_reach h0 (truth_conn (0, 0) w start ∅ K' _ J_start hr rfl ?_), h0, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro c (hc | hc)
      · simp at hc
      · simp only [start, List.map_cons, List.map_nil, List.mem_singleton] at hc; subst hc; exact .refl
    all_goals first
      | (intro hc
         have := h2 _ (by simp [start]) hc
         simp [start] at this)
      | (rw [h3, hl]; simp)
  · rintro w ⟨hw, -⟩ w' ⟨hw', -⟩ e
    obtain ⟨K', hr⟩ := run_of w hw
    obtain ⟨K'', hr'⟩ := run_of w' hw'
    exact truth_inj w w' start ∅ K' K'' J_start hr hr' e
  · rintro X ⟨hX, hc⟩
    obtain ⟨w, h1, h2, h3⟩ := rooted_word hX
    exact ⟨w, ⟨h1, h2.trans hc⟩, h3⟩

/-- **The twigs are the beginnings** of the twigs with no open cells. -/
theorem begins (w : List L) : (∃ b, HasOpen w b) ↔ ∃ v, HasOpen (w ++ v) 0 := by
  constructor
  · rintro ⟨b, ⟨q, K⟩, h1, -⟩
    have key : ∀ (q : List OpenCell) (K : Finset Cell), ∃ v K', run ⟨q, K⟩ v = some ⟨[], K'⟩ := by
      intro q
      induction q with
      | nil => exact fun K => ⟨[], K, rfl⟩
      | cons a q ih =>
        intro K
        obtain ⟨v, K', h⟩ := ih (K ∪ settled a .L1)
        exact ⟨.L1 :: v, K', by rw [run_cons (T' := ⟨q, K ∪ settled a .L1⟩) (by simp [step, newOpen]), h]⟩
    obtain ⟨v, K', h⟩ := key q K
    exact ⟨v, ⟨[], K'⟩, (run_append (T := start) h1).trans h, rfl⟩
  · rintro ⟨v, T, h, -⟩
    unfold grow at h
    rw [List.foldlM_append] at h
    cases hw : List.foldlM step start w with
    | none => rw [hw] at h; simp at h
    | some T' => exact ⟨_, T', hw, rfl⟩

end KlarnerRivest
