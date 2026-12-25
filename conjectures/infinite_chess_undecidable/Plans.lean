import conjectures.infinite_chess_undecidable.Checks

/-! # Black's plans -/

namespace InfiniteChess

variable {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb : Square}

/-- A queen that looks at the square `i` is seen from there. -/
theorem seen_queen (hL : Good L) (h : Rel W L o qa qb st b pa pb) {D : Dir} (hD : D ∈ dirs) {i : ℕ}
    (hi : Inner 1 i) {q : Square} (hq : b q = some (true, .queen)) (hsl : Slides b (pos o i) (vec D) q) :
    seen L st true D i = true := by
  obtain ⟨n, hw⟩ := walk32 o h.border hD hi
  unfold seen
  rw [decide_eq_true_eq]
  rcases h.source hw hsl (by rw [hq]; simp) with ⟨h1, h2⟩ | ⟨h1, r, h2⟩
  · left
    rw [h2, h.win _ hw.lt h1] at hq
    exact dec_queen hq
  · right
    refine ⟨h1, ?_⟩
    by_cases h3 : lineOf L (walk st.w D 32 i) D = 0
    · exact Or.inl ⟨rfl, h3⟩
    · right
      refine ⟨h3, ?_⟩
      obtain ⟨h4, h5⟩ := lineOf_spec h3
      rcases h.queens q hq with ⟨h6, rfl⟩ | ⟨h6, rfl⟩
      · exact Or.inl ((h.sa h6).line_num hL h.toBase h6 h4 h5 (h.seen_line hL hD hw hsl h2 (List.mem_of_getElem? h5) hq)).symm
      · exact Or.inr ((h.sb h6).line_num hL h.toBase h6 h4 h5 (h.seen_line hL hD hw hsl h2 (List.mem_of_getElem? h5) hq)).symm

/-- If `att` says no, then Black's king is not in check. -/
theorem att_sound (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hk : Inner 3 st.k)
    (ha : att L st true = false) : ¬ InCheck b false := by
  rintro ⟨K, Q, p, hK, hQ, hatt⟩
  obtain rfl := (h.king K).1 hK
  simp only [Bool.not_false] at hQ hatt
  unfold att at ha
  simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at ha
  obtain ⟨h1, h2, h3⟩ := ha
  rcases h.kinds Q p hQ with rfl | rfl | rfl | rfl
  · obtain ⟨D, hD, hv⟩ := mem_dirs_of_vec (neg_vec hatt)
    have it : Inner 2 (stp D st.k) := stp_inner hD hk
    have eT : Q = pos o (stp D st.k) := by rw [pos_stp hD (hk.mono (by norm_num)), hv]; abel
    rw [eT, h.win _ it.lt (h.inner _ it.lt (it.mono (by norm_num)))] at hQ
    exact dec_king _ hQ
  · obtain ⟨d, hd, hsl⟩ := hatt
    obtain ⟨D, hD, hv⟩ := mem_dirs_of_vec (neg_vec hd)
    have h4 := slides_symm hsl
    rw [← hv] at h4
    exact h1 D hD (seen_queen hL h hD (hk.mono (by norm_num)) hQ h4)
  · obtain ⟨D, hD, hv⟩ := mem_hops_of_vec (neg_jump hatt)
    have it : Inner 1 (stp D st.k) := hop_inner hD hk
    have eT : Q = pos o (stp D st.k) := by rw [pos_hop hD (hk.mono (by norm_num)), hv]; abel
    rw [eT, h.win _ it.lt (h.inner _ it.lt it)] at hQ
    exact h2 D hD (dec_knight hQ)
  · obtain ⟨D, hD, hv⟩ : ∃ D ∈ low, pos o st.k - Q = -vec D := by
      rcases hatt with h2 | h2
      · exact ⟨(0, 33), by decide, by rw [h2]; decide⟩
      · exact ⟨(0, 31), by decide, by rw [h2]; decide⟩
    have it : Inner 2 (stp D st.k) := stp_inner (low_sub hD) hk
    have eT : Q = pos o (stp D st.k) := by
      rw [pos_stp (low_sub hD) (hk.mono (by norm_num)), ← sub_neg_eq_add, ← hv]; abel
    rw [eT, h.win _ it.lt (h.inner _ it.lt (it.mono (by norm_num)))] at hQ
    exact h3 D hD (dec_pawn hQ)

theorem reach_sound {w k : ℕ} (hb : Base W L o w k b) {D : Dir} (hD : D ∈ dirs) {t : ℕ} : ∀ n i, Inner 1 i →
    reach w D t n i = true → Slides b (pos o i) (vec D) (pos o t) ∧ t < 1024 := by
  intro n
  induction n with
  | zero => intro i _ h; simp [reach] at h
  | succ n ih =>
    intro i hi h
    have hp := pos_stp (o := o) hD hi
    unfold reach at h
    rw [decide_eq_true_eq] at h
    rcases h with rfl | ⟨h1, h2, h3⟩
    · exact ⟨⟨1, one_pos, by rw [hp, one_smul], fun m h1 h2 => by omega⟩, (stp_inner (m := 0) hD hi).lt⟩
    · obtain ⟨⟨m, h4, h5, h6⟩, h7⟩ := ih _ h2 h3
      refine ⟨⟨m + 1, by omega, by rw [h5, hp, add_smul, one_smul]; abel, fun l h8 h9 => ?_⟩, h7⟩
      obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rcases Nat.eq_zero_or_pos l with rfl | h10
      · rw [zero_add, one_smul, ← hp, hb.win _ h2.lt (by omega), h1]; rfl
      · rw [← h6 l h10 (by omega), hp, add_smul, one_smul]
        congr 1; abel

theorem dec_black_kind {c : ℕ} {kd : Kind} (h : dec c = some (false, kd)) :
    ((c = 1 ∨ c = 7) ∧ kd = .pawn) ∨ (c = 2 ∧ kd = .knight) ∨ (c = 3 ∧ kd = .bishop) ∨
    (c = 4 ∧ kd = .rook) ∨ (c = 5 ∧ kd = .queen) ∨ (c = 6 ∧ kd = .king) := by
  unfold dec at h; split at h <;> simp_all

/-- What `shape` accepts is a possible way for Black's piece. -/
theorem shape_sound {w k : ℕ} (hb : Base W L o w k b) {s t : ℕ} (hs : Inner 2 s)
    (hsh : shape w (cell w s) s t = true) : t < 1024 ∧ ∃ kd, dec (cell w s) = some (false, kd) ∧
      (if kd = .pawn then
        (Attacks b (pos o s) (pos o t) (false, kd) ∧ cell w t ≠ 0) ∨
          (pos o t = pos o s + (0, forward false) ∧ cell w t = 0)
      else Attacks b (pos o s) (pos o t) (false, kd)) := by
  have hs1 : Inner 1 s := hs.mono (by norm_num)
  unfold shape at hsh
  have slide : ∀ l : List Dir, (∀ D ∈ l, D ∈ dirs) → (l.any fun D => reach w D t 32 s) = true →
      t < 1024 ∧ ∃ D ∈ l, Slides b (pos o s) (vec D) (pos o t) := by
    intro l hl h
    rw [List.any_eq_true] at h
    obtain ⟨D, hD, h⟩ := h
    obtain ⟨h1, h2⟩ := reach_sound hb (hl D hD) 32 s hs1 h
    exact ⟨h2, D, hD, h1⟩
  split_ifs at hsh with h1 h2 h3 h4 h5
  · rw [decide_eq_true_eq] at hsh
    rcases hsh with ⟨rfl, h⟩ | ⟨h, rfl | rfl⟩
    · refine ⟨(stp_inner (m := 0) (by decide) hs1).lt, .pawn, by rw [h1]; rfl, ?_⟩
      rw [ite_eq_left rfl]
      exact Or.inr ⟨pos_stp (by decide) hs1, h⟩
    · refine ⟨(stp_inner (m := 0) (by decide) hs1).lt, .pawn, by rw [h1]; rfl, ?_⟩
      rw [ite_eq_left rfl]
      exact Or.inl ⟨Or.inr (by rw [pos_stp (by decide) hs1, add_sub_cancel_left]; rfl), h⟩
    · refine ⟨(stp_inner (m := 0) (by decide) hs1).lt, .pawn, by rw [h1]; rfl, ?_⟩
      rw [ite_eq_left rfl]
      exact Or.inl ⟨Or.inl (by rw [pos_stp (by decide) hs1, add_sub_cancel_left]; rfl), h⟩
  · rw [List.any_eq_true] at hsh
    obtain ⟨D, hD, h⟩ := hsh
    rw [decide_eq_true_eq] at h
    subst h
    refine ⟨(hop_inner (m := 0) hD hs).lt, .knight, by rw [h2]; rfl, ?_⟩
    rw [ite_eq_right (by simp)]
    change pos o (stp D s) - pos o s ∈ jumps
    rw [pos_hop hD hs, add_sub_cancel_left]
    exact vec_mem_hops hD
  · obtain ⟨h, D, hD, h'⟩ := slide _ (fun D => diag_sub) hsh
    exact ⟨h, .bishop, by rw [h3]; rfl, by rw [ite_eq_right (by simp)]; exact ⟨_, vec_mem_diag hD, h'⟩⟩
  · obtain ⟨h, D, hD, h'⟩ := slide _ (fun D => orth_sub) hsh
    exact ⟨h, .rook, by rw [h4]; rfl, by rw [ite_eq_right (by simp)]; exact ⟨_, vec_mem_orth hD, h'⟩⟩
  · obtain ⟨h, D, hD, h'⟩ := slide _ (fun D => id) hsh
    exact ⟨h, .queen, by rw [h5]; rfl, by rw [ite_eq_right (by simp)]; exact ⟨_, vec_mem hD, h'⟩⟩
  · rw [decide_eq_true_eq, List.any_eq_true] at hsh
    obtain ⟨h6, D, hD, h⟩ := hsh
    rw [decide_eq_true_eq] at h
    subst h
    refine ⟨(stp_inner (m := 0) hD hs1).lt, .king, by rw [h6]; rfl, ?_⟩
    rw [ite_eq_right (by simp)]
    change pos o (stp D s) - pos o s ∈ straight ∪ diagonal
    rw [pos_stp hD hs1, add_sub_cancel_left]
    exact vec_mem hD

/-- A possible way for a black piece leads to the state `rep st s t`. -/
theorem rep_sound (hL : Good L) (h : Rel W L o qa qb st b pa pb) {s t : ℕ} (hs : Inner 2 s)
    (hct : cell st.w t = 0 ∨ 9 ≤ cell st.w t) (hsh : shape st.w (cell st.w s) s t = true) :
    (¬ InCheck (move b (pos o s) (pos o t)) false → Legal b false (pos o s) (pos o t)) ∧
      Rel W L o qa qb (rep st s t) (move b (pos o s) (pos o t)) pa pb := by
  have hs1 : Inner 1 s := hs.mono (by norm_num)
  obtain ⟨ht, kd, hkd, hway⟩ := shape_sound h.toBase hs hsh
  have hct8 : cell st.w t ≠ 8 := by omega
  have hcs8 : cell st.w s ≠ 8 := h.inner _ hs1.lt hs1
  have hbs : b (pos o s) = some (false, kd) := by rw [h.win s hs1.lt hcs8, hkd]
  have hbt := h.win t ht hct8
  have hbtb : ∀ k', b (pos o t) ≠ some (false, k') := by
    intro k' e
    rw [hbt] at e
    have := dec_black e
    omega
  have hst : s ≠ t := by rintro rfl; exact hbtb kd hbs
  have htk : t ≠ st.k := by rintro rfl; exact hbtb _ ((h.king _).2 rfl)
  have hkind := dec_black_kind hkd
  have h6 : cell st.w s = 6 ↔ kd = .king := by
    rcases hkind with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp <;> omega
  have hcell : ∀ i, cell (rep st s t).w i = if i = t then cell st.w s else if i = s then 0 else cell st.w i :=
    fun i => cell_mv (cell_lt _ _) i
  have hc8 : ∀ i, cell (rep st s t).w i = 8 ↔ cell st.w i = 8 := by
    intro i
    rw [hcell]
    split_ifs with h1 h2
    · rw [h1]; exact iff_of_false hcs8 hct8
    · rw [h2]; exact iff_of_false (by norm_num) hcs8
    · rfl
  have hsq : ∀ p, b p = some (true, .queen) → p ≠ pos o s := by
    rintro p hp rfl; rw [hbs] at hp; simp at hp
  have hslot : ∀ a p, Slot W L o st.w b a p → a ≠ 100 + t →
      Slot W L o (rep st s t).w (move b (pos o s) (pos o t)) a p ∧ p ≠ pos o t := by
    intro a p hp hne
    have hpt : p ≠ pos o t := by
      rintro rfl
      have := (hp.at_iff ht).1 ⟨rfl, hct8⟩
      omega
    refine ⟨hp.step (hsq p hp.queen) hpt (fun i _ h1 h2 => h1 ((hc8 i).2 h2)) ?_, hpt⟩
    intro i hi e
    rw [hcell, ite_eq_right, ite_eq_right]
    · rintro rfl; exact hsq p hp.queen e.symm
    · rintro rfl; exact hpt e.symm
  have hnew : Rel W L o qa qb (rep st s t) (move b (pos o s) (pos o t)) pa pb := by
    have ea : (rep st s t).a ≠ 0 → st.a ≠ 0 ∧ st.a ≠ 100 + t ∧ (rep st s t).a = st.a := by
      intro h1
      simp only [rep] at h1 ⊢
      split_ifs at h1 ⊢ with h2
      · exact absurd rfl h1
      · exact ⟨h1, h2, rfl⟩
    have eb : (rep st s t).b ≠ 0 → st.b ≠ 0 ∧ st.b ≠ 100 + t ∧ (rep st s t).b = st.b := by
      intro h1
      simp only [rep] at h1 ⊢
      split_ifs at h1 ⊢ with h2
      · exact absurd rfl h1
      · exact ⟨h1, h2, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.ends, ?_, ?_, h.t0, h.t1, h.t2⟩
    · refine h.toBase.step hL (c := cell st.w s) (p := (false, kd)) hbs ?_ hkd ?_ ?_ ?_
      · intro i hi
        rw [hcell]
        simp only [pos_eq]
        by_cases h1 : i = t
        · subst h1; simp [hct8]
        · by_cases h2 : i = s
          · subst h2; simp [h1, hcs8]
          · simp [h1, h2]
      · intro i hi e _
        rw [pos_inj e]; exact hs1
      · intro l hl hlt
        exfalso
        have h1 := (ext_window (hL.leaves l hl) ht hlt).1
        rw [h1, h.start l hl] at hct8
        exact hct8 rfl
      · intro q
        rw [move_apply]
        by_cases h1 : q = pos o t
        · subst h1
          rw [ite_eq_left rfl, hbs]
          simp only [rep, Option.some.injEq, Prod.mk.injEq, true_and, pos_eq]
          split_ifs with h2
          · simp [h6.1 h2]
          · simp only [htk, iff_false]; exact fun e => h2 (h6.2 e)
        · rw [ite_eq_right h1]
          simp only [rep]
          by_cases h2 : cell st.w s = 6
          · have h3 : s = st.k := pos_inj ((h.king _).1 (by rw [hbs, h6.1 h2]))
            simp only [h2, ↓reduceIte, h1, iff_false]
            split_ifs with h4
            · simp
            · rw [h.king]; rw [h3] at h4; exact h4
          · simp only [h2, ↓reduceIte]
            split_ifs with h4
            · constructor
              · simp
              · intro e
                exfalso
                rw [e] at h4
                have h5 := pos_inj h4
                have h7 := (h.king _).2 rfl
                rw [h5, hbs] at h7
                exact h2 (h6.2 (by simpa using h7))
            · exact h.king q
    · intro q
      rw [move_apply]
      by_cases h1 : q = pos o t
      · rw [ite_eq_left h1, hbs]; simp
      rw [ite_eq_right h1]
      by_cases h2 : q = pos o s
      · rw [ite_eq_left h2]; simp
      rw [ite_eq_right h2]
      intro e
      rcases h.queens q e with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left
        have : st.a ≠ 100 + t := fun h5 => h1 (by
          rw [h4, ((h.sa h3).at_ (by omega)).2.1, h5, Nat.add_sub_cancel_left])
        exact ⟨by simp only [rep]; rw [ite_eq_right this]; exact h3, h4⟩
      · right
        have : st.b ≠ 100 + t := fun h5 => h1 (by
          rw [h4, ((h.sb h3).at_ (by omega)).2.1, h5, Nat.add_sub_cancel_left])
        exact ⟨by simp only [rep]; rw [ite_eq_right this]; exact h3, h4⟩
    · intro h1
      obtain ⟨h2, h3, h4⟩ := ea h1
      rw [h4]; exact (hslot _ _ (h.sa h2) h3).1
    · intro h1
      obtain ⟨h2, h3, h4⟩ := eb h1
      rw [h4]; exact (hslot _ _ (h.sb h2) h3).1
    · intro h1 h2; exact h.ne (ea h1).1 (eb h2).1
    · intro q hq h1 h2
      have h8 : ∀ i < 1024, cell st.w i ≠ 8 → pos o i ≠ q := fun i hi h3 => hq i hi (by rwa [Ne, hc8])
      have hqt : q ≠ pos o t := fun e => h8 t ht hct8 e.symm
      rw [move_apply, ite_eq_right hqt, ite_eq_right (fun e => h8 s hs1.lt hcs8 e.symm)]
      refine h.out q h8 (fun e => h1 ⟨?_, e.2⟩) (fun e => h2 ⟨?_, e.2⟩)
      · have : st.a ≠ 100 + t := fun h5 => hqt (by
          rw [e.2, ((h.sa e.1).at_ (by omega)).2.1, h5, Nat.add_sub_cancel_left])
        simp only [rep]; rw [ite_eq_right this]; exact e.1
      · have : st.b ≠ 100 + t := fun h5 => hqt (by
          rw [e.2, ((h.sb e.1).at_ (by omega)).2.1, h5, Nat.add_sub_cancel_left])
        simp only [rep]; rw [ite_eq_right this]; exact e.1
    · intro h1 h2
      obtain ⟨h3, -, h4⟩ := ea h1
      rw [h4] at h2; exact h.za h3 h2
    · intro h1 h2
      obtain ⟨h3, -, h4⟩ := eb h1
      rw [h4] at h2; exact h.zb h3 h2
  refine ⟨fun hsafe => ⟨kd, hbs, hbtb, ?_, hsafe⟩, hnew⟩
  split_ifs at hway ⊢ with h1
  · rcases hway with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine Or.inl ⟨h2, fun e => ?_⟩
      rw [hbt] at e
      rcases dec_none e with h4 | h4
      · exact h3 h4
      · exact hct8 h4
    · exact Or.inr ⟨h2, by rw [hbt, h3]; rfl⟩
  · exact hway

/-- The answers of the plan are legal, and they lead to the state `rep st s t`. -/
theorem ans_sound (hL : Good L) (h : Rel W L o qa qb st b pa pb) {s t : ℕ} (ha : ans L st s t = true) :
    Legal b false (pos o s) (pos o t) ∧ Rel W L o qa qb (rep st s t) (move b (pos o s) (pos o t)) pa pb ∧
      ¬ InCheck (move b (pos o s) (pos o t)) false := by
  unfold ans at ha
  rw [decide_eq_true_eq] at ha
  obtain ⟨hs, hk', hct, hsh, hatt⟩ := ha
  obtain ⟨h1, h2⟩ := rep_sound hL h hs hct hsh
  have h3 := att_sound hL h2 hk' hatt
  exact ⟨h1 h3, h2, h3⟩


/-- Black, after any move of White, has an answer that leads to `P` or keeps him safe; and this for a
bounded number of moves until `P` is reached or White has no move. -/
inductive Safe (P : Board → Prop) : Board → Prop
  | mk (b : Board) (u v : Square → Square → Square)
      (h1 : ∀ s t, Legal b true s t → Legal (move b s t) false (u s t) (v s t))
      (h2 : ∀ s t, Legal b true s t → ¬ P (move (move b s t) (u s t) (v s t)) →
        Safe P (move (move b s t) (u s t) (v s t))) : Safe P b

theorem Safe.intro {P : Board → Prop} (b : Board) (h : ∀ s t, Legal b true s t → ∃ u v,
    Legal (move b s t) false u v ∧ (P (move (move b s t) u v) ∨ Safe P (move (move b s t) u v))) : Safe P b := by
  classical
  choose! u v h1 h2 using h
  exact .mk b u v h1 fun s t hst hP => (h2 s t hst).resolve_left hP

theorem not_wins_of_safe {P : Board → Prop} (h : ∀ b, P b → Safe P b) :
    ∀ b, WhiteWins b → ¬ P b := by
  have key := not_wins (fun b => P b ∨ Safe P b) (by
    intro b hb s t hst
    have h1 : Safe P b := hb.elim (h b) id
    cases h1 with
    | mk _ u v h1 h2 =>
      by_cases hP : P (move (move b s t) (u s t) (v s t))
      · exact ⟨_, _, h1 s t hst, Or.inl hP⟩
      · exact ⟨_, _, h1 s t hst, Or.inr (h2 s t hst hP)⟩)
  exact fun b hb hP => key b hb (Or.inl hP)

theorem ans_bad {s t : ℕ} : ans L bad s t = false := by
  unfold ans
  rw [decide_eq_false_iff_not]
  rintro ⟨-, -, -, h, -⟩
  have h0 : ∀ i, cell bad.w i = 0 := by intro i; simp [cell, bad]
  rw [h0] at h
  simp [shape] at h

theorem same_eq {x y : St} (h : same x y = true) : x = y := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨y1, y2, y3, y4, y5⟩ := y
  unfold same at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5; rfl

/-- A known position, as the plan names it. -/
def Known (W : World) (L : Lines) (o qa qb : Square) (T : List St) (b : Board) : Prop :=
  ∃ x ∈ T, ∃ pa pb, Rel W L o qa qb x b pa pb ∧ ¬ InCheck b false

/-- **The checker is right.** If Black can punish every move that gives no check (`quiet`), then an accepted
plan shows that he is safe until a known position comes up. -/
theorem check_sound (hL : Good L) (T : List St)
    (quiet : ∀ st b pa pb, Rel W L o qa qb st b pa pb → ¬ InCheck b false → ∀ s t, Legal b true s t →
      ¬ InCheck (move b s t) false → ∃ u v, Legal (move b s t) false u v ∧
        Safe (Known W L o qa qb T) (move (move b s t) u v)) :
    ∀ c ms, check L T c ms = true → bad ∉ ms ∧ ∀ m ∈ ms, ∀ b pa pb, Rel W L o qa qb m b pa pb →
      ∃ u v, Legal b false u v ∧ (Known W L o qa qb T (move b u v) ∨ Safe (Known W L o qa qb T) (move b u v)) := by
  intro c
  induction c with
  | nil =>
    intro ms h
    cases ms with
    | nil => simp
    | cons m ms => simp [check] at h
  | stop s t i r ih =>
    intro ms h
    cases ms with
    | nil => simp [check] at h
    | cons m ms =>
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨h4, h5⟩ := ih ms h3
      refine ⟨?_, ?_⟩
      · rw [List.mem_cons, not_or]
        refine ⟨?_, h4⟩
        rintro rfl
        rw [ans_bad] at h1; simp at h1
      · intro m' hm' b pa pb hr
        rcases List.mem_cons.1 hm' with rfl | hm'
        · obtain ⟨h6, h7, h8⟩ := ans_sound hL hr h1
          refine ⟨_, _, h6, Or.inl ?_⟩
          rw [List.any_eq_true] at h2
          obtain ⟨⟨x, j⟩, hx, h2⟩ := h2
          rw [decide_eq_true_eq] at h2
          have h9 := h2.2
          refine ⟨x, List.fst_mem_of_mem_zipIdx hx, pa, pb, ?_, h8⟩
          have h10 : x = rep m' s t := (same_eq h9).symm
          rw [h10]; exact h7
        · exact h5 m' hm' b pa pb hr
  | go s t c r ihc ihr =>
    intro ms h
    cases ms with
    | nil => simp [check] at h
    | cons m ms =>
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨h4, h5⟩ := ihr ms h3
      refine ⟨?_, ?_⟩
      · rw [List.mem_cons, not_or]
        refine ⟨?_, h4⟩
        rintro rfl
        rw [ans_bad] at h1; simp at h1
      · intro m' hm' b pa pb hr
        rcases List.mem_cons.1 hm' with rfl | hm'
        · obtain ⟨h6, h7, h8⟩ := ans_sound hL hr h1
          refine ⟨_, _, h6, Or.inr (.intro _ fun S T' hS => ?_)⟩
          obtain ⟨h9, h10⟩ := ihc _ h2
          by_cases hc : InCheck (move (move b (pos o s) (pos o t)) S T') false
          · rcases moves_complete hL h7 h8 hS hc with h11 | ⟨m, h11, pa', pb', h12⟩
            · exact absurd h11 h9
            · exact h10 m h11 _ _ _ h12
          · obtain ⟨u, v, h11, h12⟩ := quiet _ _ _ _ h7 h8 S T' hS hc
            exact ⟨u, v, h11, Or.inr h12⟩
        · exact h5 m' hm' b pa pb hr

/-- The same, from the position itself. -/
theorem check_safe (hL : Good L) (T : List St)
    (quiet : ∀ st b pa pb, Rel W L o qa qb st b pa pb → ¬ InCheck b false → ∀ s t, Legal b true s t →
      ¬ InCheck (move b s t) false → ∃ u v, Legal (move b s t) false u v ∧
        Safe (Known W L o qa qb T) (move (move b s t) u v))
    {c : Cert} (hc : check L T c (moves L st) = true) (h : Rel W L o qa qb st b pa pb) (hs : ¬ InCheck b false) :
    Safe (Known W L o qa qb T) b := by
  obtain ⟨h1, h2⟩ := check_sound hL T quiet c _ hc
  refine .intro _ fun s t hst => ?_
  by_cases hc : InCheck (move b s t) false
  · rcases moves_complete hL h hs hst hc with h3 | ⟨m, h3, pa', pb', h4⟩
    · exact absurd h3 h1
    · exact h2 m h3 _ _ _ h4
  · obtain ⟨u, v, h3, h4⟩ := quiet _ _ _ _ h hs s t hst hc
    exact ⟨u, v, h3, Or.inr h4⟩

end InfiniteChess
