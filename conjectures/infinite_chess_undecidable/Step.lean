import conjectures.infinite_chess_undecidable.Window

/-! # One move, on the board and in the window -/

namespace InfiniteChess

variable {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb : Square}

theorem pos_eq {i j : ℕ} : pos o i = pos o j ↔ i = j := ⟨pos_inj, fun h => h ▸ rfl⟩


theorem move_apply (b : Board) (s t q : Square) :
    move b s t q = if q = t then b s else if q = s then none else b q := by
  unfold move
  by_cases h1 : q = t
  · subst h1; simp
  · rw [Function.update_of_ne h1]
    by_cases h2 : q = s
    · subst h2; simp [h1]
    · rw [Function.update_of_ne h2]; simp [h1, h2]

theorem ext_window {l : ℕ × Dir} (hl : Leaves l) {i : ℕ} (hi : i < 1024) (h : onLine W o l (pos o i)) :
    i = l.1 ∧ ¬ Inner 1 i := by
  obtain ⟨n, h, -⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hl
  obtain ⟨e, D⟩ := l
  simp only [orth, List.mem_cons, List.not_mem_nil, or_false] at h2
  suffices i = e by subst this; exact ⟨rfl, h3⟩
  unfold Inner at *
  rcases h2 with rfl | rfl | rfl | rfl <;>
    simp only [pos, stp, vec, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, nsmul_eq_mul] at h h1 h3 h4 ⊢ <;>
    omega

/-- The squares of the line behind the first one are outside the window. -/
theorem ext_far {l : ℕ × Dir} (hl : Leaves l) {i n : ℕ} (hi : i < 1024) (h : pos o i = pos o l.1 + n • vec l.2) :
    i = l.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  obtain ⟨e, D⟩ := l
  simp only [orth, List.mem_cons, List.not_mem_nil, or_false] at h2
  unfold Inner at *
  rcases h2 with rfl | rfl | rfl | rfl <;>
    simp only [pos, stp, vec, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, nsmul_eq_mul] at h h1 h3 h4 ⊢ <;>
    omega

/-- A queen that stands behind an open end of the window stands on a square of `Z`. -/
theorem Rel.queen_z (hL : Good L) (h : Rel W L o qa qb st b pa pb) {l : ℕ × Dir} (hl : l ∈ L) {n : ℕ}
    (hq : b (pos o l.1 + n • vec l.2) = some (true, .queen)) : W.Z (pos o l.1 + n • vec l.2) := by
  have key : ∀ a p, a ≠ 0 → Slot W L o st.w b a p → (a < 100 → W.Z p) → pos o l.1 + n • vec l.2 = p →
      W.Z (pos o l.1 + n • vec l.2) := by
    intro a p h0 hs hz e
    rcases Nat.lt_or_ge a 100 with h1 | h1
    · rw [e]; exact hz h1
    · exfalso
      obtain ⟨h2, h3, h4⟩ := hs.at_ h1
      have h5 := ext_far (hL.leaves l hl) h2.lt (e.trans h3).symm
      rw [h5, h.start l hl] at h4; norm_num at h4
  rcases h.queens _ hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ _ h1 (h.sa h1) (h.za h1) h2
  · exact key _ _ h1 (h.sb h1) (h.zb h1) h2

/-- What Black's king sees through an open end is a square of the line, or the white piece at its end. -/
theorem Rel.vis (hL : Good L) (h : Rel W L o qa qb st b pa pb) {l : ℕ × Dir} (hl : l ∈ L) {n : ℕ}
    (hf : ∀ m < n, b (pos o l.1 + m • vec l.2) = none) :
    onLine W o l (pos o l.1 + n • vec l.2) ∨ ((∀ m, n ≤ m → W.Z (pos o l.1 + m • vec l.2) →
      ∃ m', n < m' ∧ m' < m ∧ W.β (pos o l.1 + m' • vec l.2) ≠ none) ∧
      ∃ k, k ≠ .queen ∧ b (pos o l.1 + n • vec l.2) = some (true, k)) := by
  rcases h.ends l hl with h1 | ⟨e, h1, h1', k, h2⟩
  · exact Or.inl ⟨n, rfl, fun m _ => h1 m⟩
  rcases Nat.lt_or_ge n e with h3 | h3
  · exact Or.inl ⟨n, rfl, fun m hm => h1 m (by omega)⟩
  have hz : ¬ W.Z (pos o l.1 + e • vec l.2) := fun h4 => by
    obtain ⟨m', h5, h6, -⟩ := h1' e le_rfl h4; omega
  have hbe : b (pos o l.1 + e • vec l.2) = some (true, k) := by
    rw [← h2]
    apply h.out
    · intro i hi h8 he
      have h4 := ext_far (hL.leaves l hl) hi he
      rw [h4, h.start l hl] at h8; exact h8 rfl
    · rintro ⟨h4, h5⟩
      exact hz (h.queen_z hL hl (by rw [h5]; exact (h.sa h4).queen))
    · rintro ⟨h4, h5⟩
      exact hz (h.queen_z hL hl (by rw [h5]; exact (h.sb h4).queen))
  have hkq : k ≠ .queen := by rintro rfl; exact hz (h.queen_z hL hl hbe)
  obtain rfl : n = e := by
    rcases h3.lt_or_eq with h4 | h4
    · rw [hf e h4] at hbe; simp at hbe
    · exact h4.symm
  exact Or.inr ⟨h1', k, hkq, hbe⟩

/-- One piece moves, on the board and in the window. -/
theorem Base.step {w k w' k' : ℕ} (h : Base W L o w k b) {S T : Square} {p : Piece} {c : ℕ}
    (hL : Good L) (hS : b S = some p)
    (hw : ∀ i < 1024, cell w' i = if pos o i = T ∧ cell w i ≠ 8 then c else
      if pos o i = S ∧ cell w i ≠ 8 then 0 else cell w i)
    (hc : dec c = some p) (hSi : ∀ i < 1024, pos o i = S → cell w i ≠ 8 → Inner 1 i)
    (hext : ∀ l ∈ L, onLine W o l T → p = (true, .queen))
    (hk : ∀ q, move b S T q = some (false, .king) ↔ q = pos o k') : Base W L o w' k' (move b S T) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp [dec] at hc
  have hc8 : c ≠ 8 := by rintro rfl; simp [dec] at hc
  have h8 : ∀ i < 1024, cell w' i = 8 ↔ cell w i = 8 := by
    intro i hi
    rw [hw i hi]
    split_ifs with h1 h2
    · exact iff_of_false hc8 h1.2
    · exact iff_of_false (by norm_num) h2.2
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hk, ?_⟩
  · intro i hi h1
    rw [Ne, h8 i hi] at h1
    rw [move_apply, hw i hi]
    simp only [h1, not_false_eq_true, and_true, ne_eq]
    split_ifs with h2 h3
    · rw [hS, hc]
    · rfl
    · exact h.win i hi h1
  · intro i hi h1
    rw [hw i hi]
    split_ifs with h2 h3
    · exact hc0
    · exact absurd (hSi i hi h3.1 h3.2) h1
    · exact h.border i hi h1
  · intro i hi h1
    rw [Ne, h8 i hi]
    exact h.inner i hi h1
  · intro l hl
    rw [h8 _ (hL.leaves l hl).1]
    exact h.start l hl
  · intro l hl q hq
    rw [move_apply]
    split_ifs with h1 h2
    · subst h1; right; rw [hS, hext l hl hq]
    · left; rfl
    · exact h.ext l hl q hq
  · intro q kd
    rw [move_apply]
    split_ifs with h1 h2
    · rw [hS]; intro e; exact h.kinds S kd (by rw [hS, e])
    · simp
    · exact h.kinds q kd

theorem cell_mv {w s t c : ℕ} (hc : c < 16) (i : ℕ) :
    cell (put (put w s 0) t c) i = if i = t then c else if i = s then 0 else cell w i := by
  rw [cell_put hc, cell_put (by norm_num)]

/-- White's king is never moved by a black king's square. -/
theorem king_step {k : ℕ} (hk : ∀ q, b q = some (false, .king) ↔ q = pos o k) {S T : Square} {kd : Kind}
    (hS : b S = some (true, kd)) (hT : T ≠ pos o k) (q : Square) :
    move b S T q = some (false, .king) ↔ q = pos o k := by
  rw [move_apply]
  split_ifs with h1 h2
  · subst h1; rw [hS]; simp [hT]
  · subst h2
    constructor
    · simp
    · intro e; rw [(hk _).2 e] at hS; simp at hS
  · exact hk q

theorem Slot.step {w w' a : ℕ} {p S T : Square} (h : Slot W L o w b a p) (h1 : p ≠ S) (h2 : p ≠ T)
    (h8 : ∀ i < 1024, cell w' i ≠ 8 → cell w i ≠ 8) (hw : ∀ i < 1024, pos o i = p → cell w' i = cell w i) :
    Slot W L o w' (move b S T) a p := by
  refine ⟨?_, fun h3 i hi h4 => h.far h3 i hi (h8 i hi h4), h.away, h.on, fun h3 => ?_⟩
  · rw [move_apply, ite_eq_right h2, ite_eq_right h1]; exact h.queen
  · obtain ⟨h4, h5, h6⟩ := h.at_ h3
    exact ⟨h4, h5, by rw [hw _ h4.lt h5.symm]; exact h6⟩

/-- A white knight or pawn moves inside the window. -/
theorem Rel.mv (hL : Good L) (h : Rel W L o qa qb st b pa pb) {s t c : ℕ} (hs : Inner 1 s) (ht : Inner 1 t)
    (hc : c = 9 ∨ c = 10) (hsc : cell st.w s = c) (htc : cell st.w t < 8) (htk : t ≠ st.k) :
    Rel W L o qa qb (mvAt st s t c) (move b (pos o s) (pos o t)) pa pb := by
  have hc16 : c < 16 := by omega
  have hs8 : cell st.w s ≠ 8 := by omega
  have hbs : b (pos o s) = dec c := by rw [h.win s hs.lt hs8, hsc]
  obtain ⟨kd, hkd⟩ : ∃ kd, dec c = some (true, kd) := dec_of_ge (by omega)
  have hkq : kd ≠ .queen := by
    rintro rfl
    have := dec_queen hkd
    omega
  have hst : s ≠ t := by rintro rfl; omega
  have hsq : ∀ p, b p = some (true, .queen) → p ≠ pos o s := by
    rintro p hp rfl
    rw [hbs, hkd] at hp
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hp
    exact hkq hp
  have htq : ∀ p, b p = some (true, .queen) → p ≠ pos o t := by
    rintro p hp rfl
    rw [h.win t ht.lt (by omega)] at hp
    have := dec_queen hp
    omega
  have hcell : ∀ i, cell (mvAt st s t c).w i = if i = t then c else if i = s then 0 else cell st.w i :=
    fun i => cell_mv hc16 i
  have hslot : ∀ a p, Slot W L o st.w b a p → Slot W L o (mvAt st s t c).w (move b (pos o s) (pos o t)) a p := by
    intro a p hp
    refine hp.step (hsq p hp.queen) (htq p hp.queen) ?_ ?_
    · intro i hi
      rw [hcell]
      split_ifs with h1 h2
      · subst h1; intro; omega
      · subst h2; intro; omega
      · exact id
    · intro i hi e
      rw [hcell, ite_eq_right, ite_eq_right]
      · rintro rfl; exact hsq p hp.queen e.symm
      · rintro rfl; exact htq p hp.queen e.symm
  refine ⟨?_, ?_, fun h1 => hslot _ _ (h.sa h1), fun h1 => hslot _ _ (h.sb h1), h.ne, ?_,
    h.ends, h.za, h.zb, h.t0, h.t1, h.t2⟩
  · refine h.toBase.step hL (c := c) (p := (true, kd)) (by rw [hbs, hkd]) ?_ hkd ?_ ?_ ?_
    · intro i hi
      rw [hcell]
      simp only [pos_eq]
      split_ifs with h1 h2 h3 h4 h5 h6 h7
      all_goals first | rfl | (exfalso; subst_vars; simp_all; done) | (exfalso; subst_vars; omega)
    · intro i hi e _
      rw [pos_inj e]; exact hs
    · intro l hl hlt
      exfalso
      exact (ext_window (hL.leaves l hl) ht.lt hlt).2 ht
    · exact king_step h.king (by rw [hbs, hkd]) (pos_ne htk)
  · intro q
    rw [move_apply]
    split_ifs with h1 h2
    · rw [hbs, hkd]; intro e
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at e
      exact absurd e hkq
    · simp
    · exact h.queens q
  · intro q hq h1 h2
    have h8 : ∀ i < 1024, cell st.w i ≠ 8 → pos o i ≠ q := fun i hi h3 => by
      refine hq i hi ?_
      rw [hcell]
      split_ifs
      · omega
      · norm_num
      · exact h3
    rw [move_apply, ite_eq_right (fun e => h8 t ht.lt (by omega) e.symm), ite_eq_right (fun e => h8 s hs.lt hs8 e.symm)]
    exact h.out q h8 h1 h2


theorem cell_lift {w a : ℕ} (i : ℕ) :
    cell (lift w a) i = if 100 ≤ a ∧ i = a - 100 then 0 else cell w i := by
  unfold lift
  by_cases h : 100 ≤ a
  · simp only [h, ↓reduceIte, true_and]; exact cell_put (by norm_num) i
  · simp [h]

/-- The queen's own square in the window. -/
theorem Slot.at_iff {w a : ℕ} {p : Square} (h : Slot W L o w b a p) {i : ℕ} (hi : i < 1024) :
    (pos o i = p ∧ cell w i ≠ 8) ↔ (100 ≤ a ∧ i = a - 100) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 100 ≤ a := by
      by_contra h3
      exact h.far (by omega) i hi h2 h1
    refine ⟨h3, ?_⟩
    rw [(h.at_ h3).2.1] at h1
    exact pos_inj h1
  · rintro ⟨h1, rfl⟩
    exact ⟨(h.at_ h1).2.1.symm, by rw [(h.at_ h1).2.2]; norm_num⟩

theorem step_u {u : ℕ} (h0 : u = 0 → pa = qa ∧ pb = qb) {q : Square} (hq : QM W o pa q) :
    ((if u = 0 then 1 else 3 : ℕ) = 0 → q = qa ∧ pb = qb) ∧
    ((if u = 0 then 1 else 3 : ℕ) = 1 → QM W o qa q ∧ pb = qb) ∧
    ((if u = 0 then 1 else 3 : ℕ) = 2 → q = qa ∧ QM W o qb pb) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h0 h
    exact ⟨by norm_num, fun _ => ⟨hq, rfl⟩, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- The first queen goes to a square of the window. -/
theorem Rel.land (hL : Good L) (h : Rel W L o qa qb st b pa pb) (ha : st.a ≠ 0)
    {t : ℕ} (ht : Inner 1 t) (htc : cell st.w t < 8) (htk : t ≠ st.k) (hq : QM W o pa (pos o t)) :
    Rel W L o qa qb ⟨put (lift st.w st.a) t 13, st.k, 100 + t, st.b, if st.u = 0 then 1 else 3⟩
      (move b pa (pos o t)) (pos o t) pb := by
  have sa := h.sa ha
  have hbt : b (pos o t) ≠ some (true, .queen) := by
    rw [h.win t ht.lt (by omega)]; intro e; have := dec_queen e; omega
  have hpt : pa ≠ pos o t := by rintro rfl; exact hbt sa.queen
  have hcell : ∀ i, cell (put (lift st.w st.a) t 13) i = if i = t then 13 else
      if 100 ≤ st.a ∧ i = st.a - 100 then 0 else cell st.w i := fun i => by
    rw [cell_put (by norm_num), cell_lift]
  refine ⟨?_, ?_, fun _ => ?_, fun hb0 => ?_, fun _ hb0 => ?_, ?_, h.ends, ?_, h.zb, (step_u h.t0 hq).1, (step_u h.t0 hq).2.1,
    (step_u h.t0 hq).2.2⟩
  · refine h.toBase.step hL (c := 13) (p := (true, .queen)) sa.queen ?_ rfl ?_ (fun _ _ _ => rfl) ?_
    · intro i hi
      rw [hcell]
      simp only [pos_eq, sa.at_iff hi]
      by_cases h1 : i = t
      · subst h1; simp [show cell st.w i ≠ 8 by omega]
      · simp [h1]
    · intro i hi e h8
      obtain ⟨h1, h2⟩ := (sa.at_iff hi).1 ⟨e, h8⟩
      rw [h2]; exact (sa.at_ h1).1
    · exact king_step h.king sa.queen (pos_ne htk)
  · intro q
    rw [move_apply]
    by_cases h1 : q = pos o t
    · intro _; exact Or.inl ⟨by simp, h1⟩
    rw [ite_eq_right h1]
    by_cases h2 : q = pa
    · rw [ite_eq_left h2]; simp
    rw [ite_eq_right h2]
    intro e
    rcases h.queens q e with h3 | h3
    · exact absurd h3.2 h2
    · exact Or.inr h3
  · refine ⟨by rw [move_apply, ite_eq_left rfl]; exact sa.queen, fun h1 => ?_, fun h1 => ?_,
      fun _ h1 => ?_, fun _ => ?_⟩
    · simp only at h1; omega
    · simp only at h1; omega
    · simp only at h1; omega
    · simp only [Nat.add_sub_cancel_left]
      exact ⟨ht, trivial, by rw [hcell]; simp⟩
  · have sb := h.sb hb0
    refine sb.step (fun e => h.ne ha hb0 e.symm) (fun e => hbt (e ▸ sb.queen)) ?_ ?_
    · intro i hi
      rw [hcell]
      split_ifs with h1 h2
      · subst h1; intro; omega
      · intro; rw [h2.2, (sa.at_ h2.1).2.2]; norm_num
      · exact id
    · intro i hi e
      rw [hcell, ite_eq_right, ite_eq_right]
      · rintro ⟨h1, h2⟩
        exact h.ne ha hb0 (by rw [← e, h2]; exact (sa.at_ h1).2.1)
      · rintro rfl; rw [← e] at sb; exact hbt sb.queen
  · intro e
    exact hbt (e ▸ (h.sb hb0).queen)
  · intro q hq h1 h2
    have h8 : ∀ i < 1024, cell st.w i ≠ 8 → pos o i ≠ q := fun i hi h3 => by
      refine hq i hi ?_
      simp only
      rw [hcell]
      split_ifs
      · norm_num
      · norm_num
      · exact h3
    rw [move_apply, ite_eq_right (fun e => h8 t ht.lt (by omega) e.symm)]
    by_cases h3 : q = pa
    · have h4 : st.a < 100 := by
        by_contra h4
        obtain ⟨h5, h6, h7⟩ := sa.at_ (by omega)
        exact h8 _ h5.lt (by omega) (h6 ▸ h3.symm)
      rw [ite_eq_left h3, h3, W.empty _ (h.za ha h4)]
    · rw [ite_eq_right h3]
      exact h.out q h8 (fun e => h3 e.2) h2
  · intro _ h1; simp only at h1; omega

/-- The first queen goes out on the line `l`. -/
theorem Rel.exit (hL : Good L) (h : Rel W L o qa qb st b pa pb) (ha : st.a ≠ 0)
    {n : ℕ} {l : ℕ × Dir} (hn : 2 ≤ n)
    (hl : L[n - 2]? = some l) {q : Square} (hlq : onLine W o l q) (hbq : b q ≠ some (true, .queen))
    (hq : QM W o pa q) :
    Rel W L o qa qb ⟨lift st.w st.a, st.k, n, st.b, if st.u = 0 then 1 else 3⟩ (move b pa q) q pb := by
  have sa := h.sa ha
  have hlL : l ∈ L := List.mem_of_getElem? hl
  have hn98 : n < 100 := by
    have := (List.getElem?_eq_some_iff.1 hl).1
    have := hL.short
    omega
  have hqw : ∀ i < 1024, pos o i = q → cell st.w i = 8 := by
    rintro i hi rfl
    rw [(ext_window (hL.leaves l hlL) hi hlq).1]
    exact h.start l hlL
  refine ⟨?_, ?_, fun _ => ?_, fun hb0 => ?_, fun _ hb0 => ?_, ?_, h.ends, ?_, h.zb, (step_u h.t0 hq).1, (step_u h.t0 hq).2.1,
    (step_u h.t0 hq).2.2⟩
  · refine h.toBase.step hL (c := 13) (p := (true, .queen)) sa.queen ?_ rfl ?_ (fun _ _ _ => rfl) ?_
    · intro i hi
      rw [cell_lift]
      simp only [sa.at_iff hi]
      rw [ite_eq_right (c := pos o i = q ∧ cell st.w i ≠ 8)]
      rintro ⟨h1, h2⟩
      exact h2 (hqw i hi h1)
    · intro i hi e h8
      obtain ⟨h1, h2⟩ := (sa.at_iff hi).1 ⟨e, h8⟩
      rw [h2]; exact (sa.at_ h1).1
    · refine king_step h.king sa.queen ?_
      rintro rfl
      rcases h.ext l hlL _ hlq with h1 | h1 <;> rw [(h.king _).2 rfl] at h1 <;> simp at h1
  · intro q'
    rw [move_apply]
    by_cases h1 : q' = q
    · intro _; exact Or.inl ⟨by simp only; omega, h1⟩
    rw [ite_eq_right h1]
    by_cases h2 : q' = pa
    · rw [ite_eq_left h2]; simp
    rw [ite_eq_right h2]
    intro e
    rcases h.queens q' e with h3 | h3
    · exact absurd h3.2 h2
    · exact Or.inr h3
  · refine ⟨by rw [move_apply, ite_eq_left rfl]; exact sa.queen, fun _ i hi h1 h2 => ?_, fun h1 => ?_,
      fun _ _ => ⟨l, hl, hlq⟩, fun h1 => ?_⟩
    · rw [cell_lift] at h1
      have h3 := hqw i hi h2
      split_ifs at h1 with h4
      · rw [h4.2, (sa.at_ h4.1).2.2] at h3; norm_num at h3
      · exact h1 h3
    · simp only at h1; omega
    · simp only at h1; omega
  · have sb := h.sb hb0
    refine sb.step (fun e => h.ne ha hb0 e.symm) (fun e => hbq (e ▸ sb.queen)) ?_ ?_
    · intro i hi
      rw [cell_lift]
      split_ifs with h2
      · intro; rw [h2.2, (sa.at_ h2.1).2.2]; norm_num
      · exact id
    · intro i hi e
      rw [cell_lift, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h.ne ha hb0 (by rw [← e, h2]; exact (sa.at_ h1).2.1)
  · intro e
    exact hbq (e ▸ (h.sb hb0).queen)
  · intro q' hq' h1 h2
    have h8 : ∀ i < 1024, cell st.w i ≠ 8 → pos o i ≠ q' := fun i hi h3 => by
      refine hq' i hi ?_
      simp only
      rw [cell_lift]
      split_ifs
      · norm_num
      · exact h3
    rw [move_apply, ite_eq_right (fun e => h1 ⟨by simp only; omega, e⟩)]
    by_cases h3 : q' = pa
    · have h4 : st.a < 100 := by
        by_contra h4
        obtain ⟨h5, h6, h7⟩ := sa.at_ (by omega)
        exact h8 _ h5.lt (by omega) (h6 ▸ h3.symm)
      rw [ite_eq_left h3, h3, W.empty _ (h.za ha h4)]
    · rw [ite_eq_right h3]
      exact h.out q' h8 (fun e => h3 e.2) h2
  · exact fun _ _ => hlq.z

/-- The two queens change names. -/
def St.swap (st : St) : St := ⟨st.w, st.k, st.b, st.a, if st.u = 1 then 2 else if st.u = 2 then 1 else st.u⟩

theorem Rel.swap (h : Rel W L o qa qb st b pa pb) : Rel W L o qb qa st.swap b pb pa := by
  refine ⟨h.toBase, fun q hq => (h.queens q hq).symm, h.sb, h.sa, fun h1 h2 e => h.ne h2 h1 e.symm,
    fun q hq h1 h2 => h.out q hq h2 h1, h.ends, h.zb, h.za, ?_, ?_, ?_⟩
  all_goals
    unfold St.swap
    simp only
    intro hu
  · have : st.u = 0 := by split_ifs at hu <;> omega
    exact (h.t0 this).symm
  · have : st.u = 2 := by split_ifs at hu <;> omega
    exact (h.t2 this).symm
  · have : st.u = 1 := by split_ifs at hu <;> omega
    exact (h.t1 this).symm

theorem swap_swap (st : St) : st.swap.swap = st := by
  obtain ⟨w, k, a, b, u⟩ := st
  simp only [St.swap, St.mk.injEq, true_and]
  split_ifs
  all_goals omega

end InfiniteChess
