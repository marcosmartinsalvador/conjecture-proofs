import conjectures.infinite_chess_undecidable.Step

/-! # All checks that White can give -/

namespace InfiniteChess

variable {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb : Square}

theorem vec_inj {D : Dir} (hD : D ∈ dirs) {m n : ℕ} (h : m • vec D = n • vec D) : m = n := by
  have h0 : vec D ≠ 0 := (by decide : ∀ D ∈ dirs, vec D ≠ 0) D hD
  have h7 : (m : ℤ) • vec D = (n : ℤ) • vec D := by rw [natCast_zsmul, natCast_zsmul]; exact h
  exact_mod_cast smul_left_injective ℤ h0 h7

/-- A queen that stands on the line number `n` has the place `n`. -/
theorem Slot.line_num (hL : Good L) {w k a n : ℕ} {p : Square} (hb : Base W L o w k b)
    (h : Slot W L o w b a p) (ha : a ≠ 0) (hn : 2 ≤ n) {l : ℕ × Dir} (hl : L[n - 2]? = some l)
    (hp : onLine W o l p) : a = n := by
  have hlL := List.mem_of_getElem? hl
  by_cases h1 : 100 ≤ a
  · exfalso
    obtain ⟨h2, h3, h4⟩ := h.at_ h1
    rw [h3] at hp
    have h5 := (ext_window (hL.leaves l hlL) h2.lt hp).1
    rw [h5, hb.start l hlL] at h4
    norm_num at h4
  · by_cases h2 : a = 1
    · exact absurd hp (h.away h2 l hlL)
    · obtain ⟨l', h3, h4⟩ := h.on (by omega) (by omega)
      have h5 := ext_unique hL hlL (List.mem_of_getElem? h3) hp h4
      subst h5
      have h6 := List.getElem?_eq_some_iff.1 h3
      have h7 := List.getElem?_eq_some_iff.1 hl
      have h8 := (List.Nodup.getElem_inj_iff hL.nodup (hi := h6.1) (hj := h7.1)).1 (h6.2.trans h7.2.symm)
      omega

/-- A queen seen through an open end stands on the line. -/
theorem Rel.seen_line (hL : Good L) (h : Rel W L o qa qb st b pa pb) {D : Dir} (hD : D ∈ dirs) {i n j r : ℕ}
    (hw : Walk o st.w D i n j) {q : Square} (hsl : Slides b (pos o i) (vec D) q) (hr : q = pos o j + r • vec D)
    (hj : (j, D) ∈ L) (hq : b q = some (true, .queen)) : onLine W o (j, D) q := by
  obtain ⟨m, hm, e, hf⟩ := hsl
  have hm' := hw.pos
  have e2 : m = n + r := by
    rw [hr, hw.sq, add_assoc, ← add_smul] at e
    exact (vec_inj hD (add_left_cancel e)).symm
  rcases h.vis hL hj (n := r) (fun m' h12 => by
    simp only
    rw [hw.sq, add_assoc, ← add_smul]; exact hf (n + m') (by omega) (by omega)) with h12 | ⟨-, kd, h12, h13⟩
  · rw [hr]; exact h12
  · simp only at h13
    rw [← hr, hq] at h13
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h13
    exact absurd h13.symm h12

/-- The queen on place `a` really can come: `comes` says so. -/
theorem comes_true (hL : Good L) (hR : Rel W L o qa qb st b pa pb) {a t : ℕ} {p d : Square}
    (hs : Slot W L o st.w b a p) (h0 : a ≠ 0)
    (ht : Inner 1 t) (hd : d ∈ straight ∪ diagonal) (h : Slides b p d (pos o t)) :
    comes L st.w t a = true := by
  have hb := hR.toBase
  set w := st.w with hw0
  have h' := slides_symm h
  obtain ⟨D, hD, hv⟩ := mem_dirs_of_vec (neg_vec hd)
  rw [← hv] at h'
  obtain ⟨n, hw⟩ := walk32 o hb.border hD ht
  have hq : b p ≠ none := by rw [hs.queen]; simp
  unfold comes
  rcases hb.source hw h' hq with ⟨h8, h1⟩ | ⟨h8, r, h1⟩
  · obtain ⟨h2, h3⟩ := (hs.at_iff hw.lt).1 ⟨h1.symm, h8⟩
    simp only [h2, ↓reduceIte, List.any_eq_true, decide_eq_true_eq]
    exact ⟨D, hD, h3⟩
  · by_cases ha : 100 ≤ a
    · exfalso
      obtain ⟨h2, h3, h4⟩ := hs.at_ ha
      have hj : ¬ Inner 1 (walk w D 32 t) := fun h5 => hb.inner _ hw.lt h5 h8
      rw [h1] at h3
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [zero_smul, add_zero] at h3
        rw [← pos_inj h3, h8] at h4
        norm_num at h4
      · exact hw.out hj r _ hr h2.lt h3
    · simp only [ha, ↓reduceIte, List.any_eq_true, decide_eq_true_eq]
      refine ⟨D, hD, h8, ?_⟩
      by_cases h9 : lineOf L (walk w D 32 t) D = 0
      · exact Or.inl h9
      · obtain ⟨h10, h11⟩ := lineOf_spec h9
        exact Or.inr (hs.line_num hL hb h0 h10 h11
          (hR.seen_line hL hD hw h' h1 (List.mem_of_getElem? h11) hs.queen)).symm

theorem slides_check (hk : ∀ q, b q = some (false, .king) ↔ q = pos o st.k) {q d : Square}
    (hq : b q = some (true, .queen)) (hd : d ∈ straight ∪ diagonal) (h : Slides b q d (pos o st.k)) :
    InCheck b false :=
  ⟨pos o st.k, q, .queen, (hk _).2 rfl, hq, d, hd, h⟩

/-- Outside the window an empty square is empty in the world, too. -/
theorem Rel.static (h : Rel W L o qa qb st b pa pb) {q : Square} (hq : b q = none) (ho : ∀ i < 1024, pos o i ≠ q) :
    W.β q = none := by
  rw [← hq]
  refine (h.out q (fun i hi _ => ho i hi) ?_ ?_).symm
  · rintro ⟨h1, rfl⟩; rw [(h.sa h1).queen] at hq; simp at hq
  · rintro ⟨h1, rfl⟩; rw [(h.sb h1).queen] at hq; simp at hq

/-- A queen on an open line that the king sees gives check, or another queen in front of her does. -/
theorem Rel.on_line (h : Rel W L o qa qb st b pa pb) {D : Dir} (hD : D ∈ dirs) {n j : ℕ}
    (hw : Walk o st.w D st.k n j) (hj : (j, D) ∈ L) {q : Square} (hq : b q = some (true, .queen))
    (hl : onLine W o (j, D) q) : InCheck b false := by
  classical
  obtain ⟨r, hr, hz⟩ := hl
  have hex : ∃ r, b (pos o j + r • vec D) ≠ none := ⟨r, by simp only at hr; rw [← hr, hq]; simp⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ m < Nat.find hex, b (pos o j + m • vec D) = none := fun m hm => by
    have := Nat.find_min hex hm
    simpa using this
  set r0 := Nat.find hex
  have h3 : b (pos o j + r0 • vec D) = some (true, .queen) := by
    have h5 : r0 ≤ r := Nat.find_min' hex (by simp only at hr; rw [← hr, hq]; simp)
    rcases h.ext (j, D) hj _ ⟨r0, rfl, fun m hm => hz m (hm.trans h5)⟩ with h4 | h4
    · exact absurd h4 h1
    · exact h4
  refine slides_check h.king h3 (neg_vec (vec_mem hD)) (slides_symm ⟨n + r0, by have := hw.pos; omega, ?_, ?_⟩)
  · rw [hw.sq, add_smul]; abel
  · intro m hm hm'
    rcases Nat.lt_or_ge m n with h4 | h4
    · exact h.toBase.free hw hm h4
    · obtain ⟨m', rfl⟩ : ∃ m', m = n + m' := ⟨m - n, by omega⟩
      rw [add_smul, ← add_assoc, ← hw.sq]
      exact h2 m' (by omega)

/-- What `look` does at the end of the ray. -/
def fin (L : Lines) (st : St) (D : Dir) (j : ℕ) : List St :=
  if cell st.w j < 8 then if Inner 1 j then land L st j else [bad]
  else if cell st.w j = 8 then exitQ st (lineOf L j D)
  else if cell st.w j = 13 then [] else disc L st j D

theorem look_spec (o : Square) (hw : ∀ i < 1024, ¬ Inner 1 i → cell st.w i ≠ 0) {D : Dir}
    (hD : D ∈ dirs) : ∀ n i, Inner 1 i → left D i ≤ n → ∃ m j, Walk o st.w D i m j ∧
      (∀ x ∈ fin L st D j, x ∈ look L st D n i) ∧
      ∀ m', 0 < m' → m' < m → ∃ l, l < 1024 ∧ Inner 1 l ∧ cell st.w l = 0 ∧
        pos o l = pos o i + m' • vec D ∧ ∀ x ∈ land L st l, x ∈ look L st D n i := by
  intro n
  induction n with
  | zero =>
    intro i hi h
    have := left_step hD hi
    omega
  | succ n ih =>
    intro i hi h
    have h0 : Inner 0 (stp D i) := stp_inner hD hi
    have hp := pos_stp (o := o) hD hi
    by_cases hc : cell st.w (stp D i) = 0
    · have h1 : Inner 1 (stp D i) := by
        by_contra h1
        exact hw _ h0.lt h1 hc
      obtain ⟨m, j, hm, hf, hl⟩ := ih _ h1 (by have := left_step hD hi; omega)
      have e : look L st D (n + 1) i = land L st (stp D i) ++ look L st D n (stp D i) := by
        rw [look, ite_eq_left hc]
      rw [e]
      have hall : ∀ m', 0 < m' → m' < m + 1 → ∃ l, l < 1024 ∧ Inner 1 l ∧ cell st.w l = 0 ∧
          pos o l = pos o i + m' • vec D ∧ ∀ x ∈ land L st l, x ∈ land L st (stp D i) ++ look L st D n (stp D i) := by
        intro m' h2 h3
        rcases Nat.lt_or_ge 1 m' with h4 | h4
        · obtain ⟨l, h5, h6, h7, h8, h9⟩ := hl (m' - 1) (by omega) (by omega)
          refine ⟨l, h5, h6, h7, ?_, fun x hx => List.mem_append_right _ (h9 x hx)⟩
          rw [h8, hp]
          obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
          rw [Nat.add_sub_cancel, add_smul, one_smul]; abel
        · obtain rfl : m' = 1 := by omega
          exact ⟨_, h0.lt, h1, hc, by rw [hp, one_smul], fun x hx => List.mem_append_left _ hx⟩
      refine ⟨m + 1, j, ⟨by omega, hm.lt, ?_, hm.ne, ?_, hm.out⟩, fun x hx => List.mem_append_right _ (hf x hx), hall⟩
      · rw [hm.sq, hp, add_smul, one_smul]; abel
      · intro m' h2 h3
        obtain ⟨l, h4, h5, h6, h7, _⟩ := hall m' h2 h3
        exact ⟨l, h4, h5, h6, h7⟩
    · refine ⟨1, stp D i, ⟨by omega, h0.lt, by rw [hp, one_smul], hc, fun m h1 h2 => by omega,
        fun h r i' => beyond hD hi h⟩, ?_, fun m h1 h2 => by omega⟩
      have e : look L st D (n + 1) i = fin L st D (stp D i) := by
        rw [look, ite_eq_right hc]; rfl
      rw [e]; exact fun x hx => hx

/-- `Q` holds after the move, for some state in the list. -/
def Found (W : World) (L : Lines) (o qa qb : Square) (l : List St) (b' : Board) : Prop :=
  bad ∈ l ∨ ∃ m ∈ l, ∃ pa' pb', Rel W L o qa qb m b' pa' pb'

theorem Found.mono {l l' : List St} {b' : Board} (h : Found W L o qa qb l b') (hl : ∀ x ∈ l, x ∈ l') :
    Found W L o qa qb l' b' := by
  rcases h with h | ⟨m, h, h'⟩
  · exact Or.inl (hl _ h)
  · exact Or.inr ⟨m, hl _ h, h'⟩

theorem white_cell {w k t : ℕ} (hb : Base W L o w k b) (ht : Inner 1 t)
    (h : ∀ k', b (pos o t) ≠ some (true, k')) : cell w t < 8 := by
  have h8 := hb.inner t ht.lt ht
  rw [hb.win t ht.lt h8] at h
  by_contra hc
  obtain ⟨kd, hkd⟩ := dec_of_ge (show 9 ≤ cell w t by omega)
  exact h kd hkd

theorem knight_found (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hk : Inner 5 st.k) {S T : Square}
    (hS : b S = some (true, .knight)) (hT : ∀ k', b T ≠ some (true, k')) (h1 : T - S ∈ jumps)
    (h2 : pos o st.k - T ∈ jumps) : Found W L o qa qb (knightM st) (move b S T) := by
  obtain ⟨D, hD, hv⟩ := mem_hops_of_vec (neg_jump h2)
  obtain ⟨E, hE, hu⟩ := mem_hops_of_vec (neg_jump h1)
  have it : Inner 3 (stp D st.k) := hop_inner hD hk
  have is : Inner 1 (stp E (stp D st.k)) := hop_inner hE it
  have eT : T = pos o (stp D st.k) := by rw [pos_hop hD (hk.mono (by norm_num)), hv]; abel
  have eS : S = pos o (stp E (stp D st.k)) := by rw [pos_hop hE (it.mono (by norm_num)), ← eT, hu]; abel
  have hct := white_cell h.toBase (it.mono (by norm_num)) (eT ▸ hT)
  have hcs : cell st.w (stp E (stp D st.k)) = 10 := by
    rw [eS, h.win _ is.lt (h.inner _ is.lt is)] at hS
    exact dec_knight hS
  have hne : stp D st.k ≠ st.k := by
    intro e
    rw [e] at eT
    rw [eT, sub_self] at h2
    revert h2; decide
  refine Or.inr ⟨mvAt st (stp E (stp D st.k)) (stp D st.k) 10, ?_, pa, pb, ?_⟩
  · unfold knightM
    rw [List.mem_flatMap]
    refine ⟨D, hD, ?_⟩
    rw [ite_eq_left hct, List.mem_flatMap]
    exact ⟨E, hE, by rw [ite_eq_left hcs]; exact List.mem_singleton_self _⟩
  · rw [eS, eT]
    exact h.mv hL is (it.mono (by norm_num)) (Or.inr rfl) hcs hct hne


theorem low_sub {D : Dir} (hD : D ∈ low) : D ∈ dirs := by revert hD; revert D; decide

theorem pawn_found (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hk : Inner 5 st.k) {S T : Square}
    (hS : b S = some (true, .pawn)) (hT : ∀ k', b T ≠ some (true, k'))
    (h1 : (((T - S = (1, 1)) ∨ T - S = (-1, 1)) ∧ b T ≠ none) ∨ (T = S + (0, 1) ∧ b T = none))
    (h2 : pos o st.k - T = (1, 1) ∨ pos o st.k - T = (-1, 1)) :
    Found W L o qa qb (pawnM st) (move b S T) := by
  obtain ⟨D, hD, hv⟩ : ∃ D ∈ low, pos o st.k - T = -vec D := by
    rcases h2 with h2 | h2
    · exact ⟨(0, 33), by decide, by rw [h2]; decide⟩
    · exact ⟨(0, 31), by decide, by rw [h2]; decide⟩
  have hD' : D ∈ dirs := low_sub hD
  have it : Inner 4 (stp D st.k) := stp_inner hD' hk
  have eT : T = pos o (stp D st.k) := by
    rw [pos_stp hD' (hk.mono (by norm_num)), ← sub_neg_eq_add, ← hv]; abel
  have hct := white_cell h.toBase (it.mono (by norm_num)) (eT ▸ hT)
  have hne : stp D st.k ≠ st.k := by
    intro e
    rw [e] at eT
    rw [eT, sub_self] at h2
    revert h2; decide
  have hbT := h.win _ it.lt (h.inner _ it.lt (it.mono (by norm_num)))
  have key : ∀ E ∈ dirs, S = pos o (stp D st.k) + vec E → cell st.w (stp E (stp D st.k)) = 9 ∧
      Rel W L o qa qb (mvAt st (stp E (stp D st.k)) (stp D st.k) 9) (move b S T) pa pb := by
    intro E hE e
    have is : Inner 3 (stp E (stp D st.k)) := stp_inner hE it
    have eS : S = pos o (stp E (stp D st.k)) := by rw [pos_stp hE (it.mono (by norm_num)), e]
    have h8 := h.inner _ is.lt (is.mono (by norm_num))
    have h9 : cell st.w (stp E (stp D st.k)) = 9 := by
      rw [eS, h.win _ is.lt h8] at hS
      exact dec_pawn hS
    refine ⟨h9, ?_⟩
    rw [eS, eT]
    exact h.mv hL (is.mono (by norm_num)) (it.mono (by norm_num)) (Or.inl rfl) h9 hct hne
  rw [← eT] at hbT
  rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · have hc0 : cell st.w (stp D st.k) ≠ 0 := by
      intro e; rw [hbT, e] at h3; exact h3 rfl
    obtain ⟨E, hE, hu⟩ : ∃ E ∈ low, T - S = -vec E := by
      rcases h1 with h1 | h1
      · exact ⟨(0, 33), by decide, by rw [h1]; decide⟩
      · exact ⟨(0, 31), by decide, by rw [h1]; decide⟩
    obtain ⟨h9, hr⟩ := key E (low_sub hE) (by rw [← eT, ← sub_neg_eq_add, ← hu]; abel)
    refine Or.inr ⟨_, ?_, pa, pb, hr⟩
    unfold pawnM
    rw [List.mem_flatMap]
    refine ⟨D, hD, ?_⟩
    rw [ite_eq_right hc0, ite_eq_left hct, List.mem_flatMap]
    exact ⟨E, hE, by rw [ite_eq_left h9]; exact List.mem_singleton_self _⟩
  · have hc0 : cell st.w (stp D st.k) = 0 := by
      rw [hbT] at h3
      rcases dec_none h3 with h4 | h4
      · exact h4
      · omega
    obtain ⟨h9, hr⟩ := key (0, 32) (by decide) (by
      rw [← eT, h1, add_assoc, show ((0, 1) : Square) + vec (0, 32) = 0 by decide, add_zero])
    refine Or.inr ⟨_, ?_, pa, pb, hr⟩
    unfold pawnM
    rw [List.mem_flatMap]
    refine ⟨D, hD, ?_⟩
    rw [ite_eq_left hc0, ite_eq_left h9]
    exact List.mem_singleton_self _

theorem not_king (h : Rel W L o qa qb st b pa pb) (hs : ¬ InCheck b false) {S T : Square}
    (hm : Legal b true S T) : T ≠ pos o st.k := by
  rintro rfl
  obtain ⟨kd, h1, h2, h3, -⟩ := hm
  have hk := (h.king _).2 rfl
  refine hs ⟨_, S, kd, hk, h1, ?_⟩
  split_ifs at h3 with h4
  · rcases h3 with h3 | h3
    · exact h3.1
    · rw [hk] at h3; simp at h3
  · exact h3

/-- A white knight or pawn at the end `j` of the king's ray moves away from a queen behind it. -/
theorem disc_found (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hs : ¬ InCheck b false) {D : Dir}
    (hD : D ∈ dirs) {j : ℕ} (hj : j < 1024) (h8 : cell st.w j ≠ 8) {T : Square} (hm : Legal b true (pos o j) T)
    {kd : Kind} (hS : b (pos o j) = some (true, kd)) (hkd : kd = .knight ∨ kd = .pawn) {q : Square}
    (hq : b q = some (true, .queen)) (hsl : Slides b (pos o j) (vec D) q) :
    Found W L o qa qb (fin L st D j) (move b (pos o j) T) := by
  have hTk := not_king h hs hm
  have hcj : dec (cell st.w j) = some (true, kd) := by rw [← h.win j hj h8, hS]
  have hc : cell st.w j = 10 ∧ kd = .knight ∨ cell st.w j = 9 ∧ kd = .pawn := by
    rcases hkd with rfl | rfl
    · exact Or.inl ⟨dec_knight hcj, rfl⟩
    · exact Or.inr ⟨dec_pawn hcj, rfl⟩
  have e : fin L st D j = disc L st j D := by
    unfold fin
    rw [ite_eq_right (by omega), ite_eq_right h8, ite_eq_right (by omega)]
  rw [e]
  unfold disc
  by_cases hi : Inner 3 j
  swap
  · rw [ite_eq_left hi]; exact Or.inl (List.mem_singleton_self _)
  rw [ite_eq_right (not_not.2 hi)]
  have hseen : seen L st true D j = true := by
    obtain ⟨n, hw⟩ := walk32 o h.border hD (hi.mono (by norm_num))
    unfold seen
    rw [decide_eq_true_eq]
    rcases h.source hw hsl (by rw [hq]; simp) with ⟨h1, h2⟩ | ⟨h1, r, h2⟩
    · left
      rw [h2, h.win _ hw.lt h1] at hq
      exact dec_queen hq
    · right
      refine ⟨h1, ?_⟩
      by_cases h3 : lineOf L (walk st.w D 32 j) D = 0
      · exact Or.inl ⟨rfl, h3⟩
      · right
        refine ⟨h3, ?_⟩
        obtain ⟨h4, h5⟩ := lineOf_spec h3
        rcases h.queens q hq with ⟨h6, rfl⟩ | ⟨h6, rfl⟩
        · exact Or.inl ((h.sa h6).line_num hL h.toBase h6 h4 h5
            (h.seen_line hL hD hw hsl h2 (List.mem_of_getElem? h5) hq)).symm
        · exact Or.inr ((h.sb h6).line_num hL h.toBase h6 h4 h5
            (h.seen_line hL hD hw hsl h2 (List.mem_of_getElem? h5) hq)).symm
  rw [ite_eq_left hseen]
  obtain ⟨kd', h1, h2, h3, -⟩ := hm
  obtain rfl : kd' = kd := by rw [hS] at h1; simpa using h1.symm
  have key : ∀ t, Inner 1 t → T = pos o t → ∀ c, cell st.w j = c → c = 9 ∨ c = 10 →
      cell st.w t < 8 ∧ Rel W L o qa qb (mvAt st j t c) (move b (pos o j) T) pa pb := by
    rintro t ht rfl c hc' hc9
    have h4 := white_cell h.toBase ht h2
    exact ⟨h4, h.mv hL (hi.mono (by norm_num)) ht hc9 hc' h4 (fun e => hTk (e ▸ rfl))⟩
  rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · rw [ite_eq_left hc]
    rw [ite_eq_right (by simp)] at h3
    obtain ⟨E, hE, hv⟩ := mem_hops_of_vec h3
    obtain ⟨h4, h5⟩ := key (stp E j) (hop_inner hE hi)
      (by rw [pos_hop hE (hi.mono (by norm_num)), hv]; abel) 10 hc (Or.inr rfl)
    refine Or.inr ⟨_, ?_, pa, pb, h5⟩
    rw [List.mem_flatMap]
    exact ⟨E, hE, by rw [ite_eq_left h4]; exact List.mem_singleton_self _⟩
  · rw [ite_eq_right (show ¬ cell st.w j = 10 by omega)]
    rw [ite_eq_left rfl] at h3
    rcases h3 with ⟨h3, h6⟩ | ⟨h3, h6⟩
    · obtain ⟨E, hE, hE', hv⟩ : ∃ E ∈ high, E ∈ dirs ∧ T - pos o j = vec E := by
        rcases h3 with h3 | h3
        · exact ⟨(33, 0), by decide, by decide, by rw [h3]; decide⟩
        · exact ⟨(31, 0), by decide, by decide, by rw [h3]; decide⟩
      have it : Inner 2 (stp E j) := stp_inner hE' hi
      have eT : T = pos o (stp E j) := by rw [pos_stp hE' (hi.mono (by norm_num)), ← hv]; abel
      obtain ⟨h4, h5⟩ := key (stp E j) (it.mono (by norm_num)) eT 9 hc (Or.inl rfl)
      refine Or.inr ⟨_, List.mem_append_right _ ?_, pa, pb, h5⟩
      rw [List.mem_flatMap]
      refine ⟨E, hE, ?_⟩
      have h7 : cell st.w (stp E j) ≠ 0 := by
        intro e0
        refine h6 ?_
        rw [eT, h.win _ it.lt (by omega), e0]
        rfl
      rw [ite_eq_left ⟨h7, h4⟩]
      exact List.mem_singleton_self _
    · have it : Inner 2 (stp (32, 0) j) := stp_inner (by decide) hi
      have eT : T = pos o (stp (32, 0) j) := by
        rw [pos_stp (by decide) (hi.mono (by norm_num)), h3]; rfl
      obtain ⟨h4, h5⟩ := key (stp (32, 0) j) (it.mono (by norm_num)) eT 9 hc (Or.inl rfl)
      refine Or.inr ⟨_, List.mem_append_left _ ?_, pa, pb, h5⟩
      rw [ite_eq_left]
      · exact List.mem_singleton_self _
      · rw [eT, h.win _ it.lt (by omega)] at h6
        rcases dec_none h6 with h7 | h7
        · exact h7
        · omega


theorem swap_u {u : ℕ} : (if (if (if u = 1 then 2 else if u = 2 then 1 else u : ℕ) = 0 then 1 else 3 : ℕ) = 1 then 2
    else if (if (if u = 1 then 2 else if u = 2 then 1 else u : ℕ) = 0 then 1 else 3 : ℕ) = 2 then 1
    else (if (if u = 1 then 2 else if u = 2 then 1 else u : ℕ) = 0 then 1 else 3 : ℕ)) =
    if u = 0 then 2 else 3 := by
  split_ifs <;> simp_all

/-- A queen lands on the square `t` of the window. -/
theorem land_found (hL : Good L) (h : Rel W L o qa qb st b pa pb) {S d : Square} {t : ℕ}
    (hS : b S = some (true, .queen)) (ht : Inner 1 t) (hc : cell st.w t < 8) (htk : t ≠ st.k)
    (hd : d ∈ straight ∪ diagonal) (hsl : Slides b S d (pos o t)) :
    Found W L o qa qb (land L st t) (move b S (pos o t)) := by
  have hq : QM W o S (pos o t) := by
    obtain ⟨n, h1, h2, h3⟩ := hsl
    exact ⟨d, hd, n, h1, h2, fun m h4 h5 h6 => h.static (h3 m h4 h5) h6⟩
  rcases h.queens S hS with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · refine Or.inr ⟨_, ?_, _, _, h.land hL h1 ht hc htk hq⟩
    unfold InfiniteChess.land
    rw [ite_eq_left ⟨h1, comes_true hL h (h.sa h1) h1 ht hd hsl⟩]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  · have h2 := (h.swap.land hL (st := st.swap) h1 ht hc htk hq).swap
    refine Or.inr ⟨_, ?_, _, _, h2⟩
    unfold InfiniteChess.land
    rw [ite_eq_left (c := st.b ≠ 0 ∧ _) ⟨h1, comes_true hL h (h.sb h1) h1 ht hd hsl⟩]
    refine List.mem_append_right _ (List.mem_singleton.2 ?_)
    simp only [St.swap, St.mk.injEq, true_and]
    exact swap_u

/-- A queen goes out on an open line that Black's king sees. -/
theorem exit_found (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hs : ¬ InCheck b false) {D : Dir}
    (hD : D ∈ dirs) {n j : ℕ} (hw : Walk o st.w D st.k n j) {S d q : Square}
    (hS : b S = some (true, .queen)) (hd : d ∈ straight ∪ diagonal) (hsl : Slides b S d q)
    (hbq : ∀ kd, b q ≠ some (true, kd)) {r : ℕ} (hr : q = pos o j + r • vec D)
    (hfr : ∀ m < r, b (pos o j + m • vec D) = none) :
    Found W L o qa qb (exitQ st (lineOf L j D)) (move b S q) := by
  have hq : QM W o S q := by
    obtain ⟨n, h1, h2, h3⟩ := hsl
    exact ⟨d, hd, n, h1, h2, fun m h4 h5 h6 => h.static (h3 m h4 h5) h6⟩
  unfold exitQ
  by_cases h0 : lineOf L j D = 0
  · rw [ite_eq_left h0]; exact Or.inl (List.mem_singleton_self _)
  rw [ite_eq_right h0]
  obtain ⟨h2, hl⟩ := lineOf_spec h0
  have hlL := List.mem_of_getElem? hl
  have hon : onLine W o (j, D) q := by
    rcases h.vis hL hlL hfr with h3 | ⟨-, kd, -, h3⟩
    · rw [hr]; exact h3
    · exact absurd h3 (by simp only; rw [← hr]; exact hbq kd)
  have hno : ∀ a p, a = lineOf L j D → Slot W L o st.w b a p → False := by
    intro a p ha hp
    obtain ⟨l', h3, h4⟩ := hp.on (by omega) (by
      have := (List.getElem?_eq_some_iff.1 hl).1
      have := hL.short
      omega)
    rw [ha, hl] at h3
    obtain rfl := Option.some.inj h3
    exact hs (h.on_line hD hw hlL hp.queen h4)
  rcases h.queens S hS with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · refine Or.inr ⟨_, ?_, _, _, h.exit hL h1 h2 hl hon (hbq _) hq⟩
    rw [ite_eq_left ⟨h1, fun e => hno _ _ e (h.sa h1)⟩]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  · have h3 := (h.swap.exit hL (st := st.swap) h1 h2 hl hon (hbq _) hq).swap
    refine Or.inr ⟨_, ?_, _, _, h3⟩
    rw [ite_eq_left (c := st.b ≠ 0 ∧ _) ⟨h1, fun e => hno _ _ e (h.sb h1)⟩]
    refine List.mem_append_right _ (List.mem_singleton.2 ?_)
    simp only [St.swap, St.mk.injEq, true_and]
    exact swap_u

theorem mem_moves_look {D : Dir} (hk : Inner 5 st.k) (hD : D ∈ dirs) {x : St}
    (hx : x ∈ look L st D 32 st.k) : x ∈ moves L st := by
  unfold moves
  rw [ite_eq_left hk]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨D, hD, hx⟩))

/-- Every check that White can give is in the list. -/
theorem moves_complete (hL : Good L) (h : Rel W L o qa qb st b pa pb) (hs : ¬ InCheck b false)
    {S T : Square} (hm : Legal b true S T) (hc : InCheck (move b S T) false) :
    Found W L o qa qb (moves L st) (move b S T) := by
  by_cases hk : Inner 5 st.k
  swap
  · left; unfold moves; rw [ite_eq_right hk]; exact List.mem_singleton_self _
  have hTk := not_king h hs hm
  have hk1 : Inner 1 st.k := hk.mono (by norm_num)
  have hm' := hm
  obtain ⟨kd, hS, hT, hmv, -⟩ := hm
  obtain ⟨K, Q, p, hK, hQ, hatt⟩ := hc
  have hK' : K = pos o st.k := (king_step h.king hS hTk K).1 hK
  subst hK'
  simp only [Bool.not_false] at hQ hatt
  have hST : S ≠ T := by rintro rfl; exact hT kd hS
  have hbK := (h.king _).2 rfl
  -- a queen that sees the king before the move
  have noq : ∀ q d, b q = some (true, .queen) → d ∈ straight ∪ diagonal → ¬ Slides b q d (pos o st.k) :=
    fun q d h1 h2 h3 => hs (slides_check h.king h1 h2 h3)
  -- the ray of a queen that gives check after the move
  have ray : ∀ q d, d ∈ straight ∪ diagonal → Slides (move b S T) q d (pos o st.k) →
      Slides b q d (pos o st.k) ∨ (∃ m : ℕ, 0 < m ∧ S = q + m • d ∧ Slides b S d (pos o st.k) ∧
        ∀ i : ℕ, 0 < i → i < m → b (q + i • d) = none) := by
    rintro q d hd ⟨n, hn, he, hf⟩
    have h1 : ∀ i : ℕ, 0 < i → i < n → b (q + i • d) = none ∨ q + i • d = S := by
      intro i h1 h2
      have := hf i h1 h2
      rw [move_apply] at this
      split_ifs at this with h3 h4
      · rw [hS] at this; simp at this
      · exact Or.inr h4
      · exact Or.inl this
    by_cases h2 : ∃ i : ℕ, 0 < i ∧ i < n ∧ q + i • d = S
    · right
      obtain ⟨m, h3, h4, h5⟩ := h2
      have hd0 : d ≠ 0 := by rintro rfl; revert hd; decide
      have hinj : ∀ i : ℕ, q + i • d = S → i = m := by
        intro i h6
        rw [← h5] at h6
        have h7 : (i : ℤ) • d = (m : ℤ) • d := by
          rw [natCast_zsmul, natCast_zsmul]; exact add_left_cancel h6
        exact_mod_cast smul_left_injective ℤ hd0 h7
      refine ⟨m, h3, h5.symm, ⟨n - m, by omega, ?_, ?_⟩, ?_⟩
      · rw [he, ← h5, add_assoc, ← add_smul]; congr 2; omega
      · intro i h6 h7
        rw [← h5, add_assoc, ← add_smul]
        rcases h1 (m + i) (by omega) (by omega) with h8 | h8
        · exact h8
        · have := hinj _ h8; omega
      · intro i h6 h7
        rcases h1 i h6 (by omega) with h8 | h8
        · exact h8
        · have := hinj _ h8; omega
    · left
      refine ⟨n, hn, he, fun i h3 h4 => ?_⟩
      rcases h1 i h3 h4 with h5 | h5
      · exact h5
      · exact absurd ⟨i, h3, h4, h5⟩ h2
  by_cases hQT : Q = T
  · -- the piece that has moved gives check
    subst hQT
    have hp : p = kd := by
      rw [move_apply, ite_eq_left rfl, hS] at hQ
      simpa using hQ.symm
    subst hp
    rcases h.kinds S p hS with rfl | rfl | rfl | rfl
    · -- the king cannot be near
      exfalso
      rw [ite_eq_right (by simp)] at hmv
      obtain ⟨D, hD, hv⟩ := mem_dirs_of_vec (neg_vec hatt)
      obtain ⟨E, hE, hu⟩ := mem_dirs_of_vec (neg_vec hmv)
      have it : Inner 4 (stp D st.k) := stp_inner hD hk
      have is : Inner 3 (stp E (stp D st.k)) := stp_inner hE it
      have eT : Q = pos o (stp D st.k) := by rw [pos_stp hD hk1, hv]; abel
      have eS : S = pos o (stp E (stp D st.k)) := by rw [pos_stp hE (it.mono (by norm_num)), ← eT, hu]; abel
      rw [eS, h.win _ is.lt (h.inner _ is.lt (is.mono (by norm_num)))] at hS
      exact dec_king _ hS
    · -- a queen
      rw [ite_eq_right (by simp)] at hmv
      obtain ⟨d, hd, hsl⟩ := hmv
      obtain ⟨d', hd', hsl'⟩ := hatt
      have hview : Slides b Q d' (pos o st.k) := by
        rcases ray Q d' hd' hsl' with h1 | ⟨m, h1, h2, h3, h4⟩
        · exact h1
        · exact absurd h3 (noq S d' hS hd')
      obtain ⟨D, hD, hv⟩ := mem_dirs_of_vec (neg_vec hd')
      have hview' := slides_symm hview
      rw [← hv] at hview'
      obtain ⟨n, j, hw, hfin, hlands⟩ := look_spec (L := L) (st := st) o h.border hD 32 st.k hk1
        (by have := left_step hD hk1; omega)
      obtain ⟨m, hm, eT, hf⟩ := hview'
      rcases lt_trichotomy m n with h1 | rfl | h1
      · obtain ⟨l, h2, h3, h4, h5, h6⟩ := hlands m hm h1
        rw [← eT] at h5
        subst h5
        exact (land_found hL h hS h3 (by omega) (fun e => hTk (e ▸ rfl)) hd hsl).mono
          fun x hx => mem_moves_look hk hD (h6 x hx)
      · rw [← hw.sq] at eT
        subst eT
        refine Found.mono ?_ fun x hx => mem_moves_look hk hD (hfin x hx)
        unfold fin
        by_cases h8 : cell st.w j = 8
        · rw [ite_eq_right (by omega), ite_eq_left h8]
          exact exit_found hL h hs hD hw hS hd hsl hT (r := 0) (by simp) (by intro m; omega)
        · have h9 : cell st.w j < 8 := by
            by_contra h9
            obtain ⟨kd, hkd⟩ := dec_of_ge (show 9 ≤ cell st.w j by omega)
            exact hT kd (by rw [h.win j hw.lt h8, hkd])
          rw [ite_eq_left h9]
          by_cases h10 : Inner 1 j
          · rw [ite_eq_left h10]
            exact land_found hL h hS h10 h9 (fun e => hTk (e ▸ rfl)) hd hsl
          · rw [ite_eq_right h10]; exact Or.inl (List.mem_singleton_self _)
      · have h8 : cell st.w j = 8 := by
          by_contra h8
          obtain ⟨p, h2, -⟩ := h.toBase.at_end hw h8
          have := hf n hw.pos h1
          rw [← hw.sq, h2] at this
          simp at this
        refine Found.mono ?_ fun x hx => mem_moves_look hk hD (hfin x hx)
        unfold fin
        rw [ite_eq_right (by omega), ite_eq_left h8]
        obtain ⟨r, rfl⟩ : ∃ r, m = n + r := ⟨m - n, by omega⟩
        refine exit_found hL h hs hD hw hS hd hsl hT (r := r) ?_ fun m' h10 => ?_
        · rw [hw.sq, eT, add_smul]; abel
        · rw [hw.sq, add_assoc, ← add_smul]; exact hf _ (by have := hw.pos; omega) (by omega)
    · -- a knight
      rw [ite_eq_right (by simp)] at hmv
      refine (knight_found hL h hk hS hT hmv hatt).mono fun x hx => ?_
      unfold moves; rw [ite_eq_left hk]; exact List.mem_append_left _ hx
    · -- a pawn
      rw [ite_eq_left rfl] at hmv
      refine (pawn_found hL h hk hS hT hmv hatt).mono fun x hx => ?_
      unfold moves; rw [ite_eq_left hk]; exact List.mem_append_right _ (List.mem_append_left _ hx)
  · -- another piece gives check
    have hQS : Q ≠ S := by
      rintro rfl
      rw [move_apply, ite_eq_right hQT, ite_eq_left rfl] at hQ
      simp at hQ
    have hbQ : b Q = some (true, p) := by
      rwa [move_apply, ite_eq_right hQT, ite_eq_right hQS] at hQ
    have hq : p = .queen := by
      rcases h.kinds Q p hbQ with rfl | rfl | rfl | rfl
      · exact absurd ⟨_, Q, _, hbK, hbQ, hatt⟩ hs
      · rfl
      · exact absurd ⟨_, Q, _, hbK, hbQ, hatt⟩ hs
      · exact absurd ⟨_, Q, _, hbK, hbQ, hatt⟩ hs
    subst hq
    obtain ⟨d, hd, hsl⟩ := hatt
    rcases ray Q d hd hsl with h1 | ⟨m, h1, h2, h3, h4⟩
    · exact absurd h1 (noq Q d hbQ hd)
    obtain ⟨D, hD, hv⟩ := mem_dirs_of_vec (neg_vec hd)
    have h3' := slides_symm h3
    rw [← hv] at h3'
    obtain ⟨n, j, hw, hfin, -⟩ := look_spec (L := L) (st := st) o h.border hD 32 st.k hk1
      (by have := left_step hD hk1; omega)
    have hback : Slides b S (vec D) Q := by
      rw [hv]
      refine slides_symm ⟨m, h1, h2, h4⟩
    have hkq : kd ≠ .queen := by
      rintro rfl; exact noq S d hS hd h3
    rcases h.toBase.source hw h3' (by rw [hS]; simp) with ⟨h5, h6⟩ | ⟨h5, r, h6⟩
    · have hkd : kd = .knight ∨ kd = .pawn := by
        rcases h.kinds S kd hS with rfl | rfl | rfl | rfl
        · exfalso
          rw [h6, h.win _ hw.lt h5] at hS
          exact dec_king _ hS
        · exact absurd rfl hkq
        · exact Or.inl rfl
        · exact Or.inr rfl
      subst h6
      exact (disc_found hL h hs hD hw.lt h5 hm' hS hkd hbQ hback).mono
        fun x hx => mem_moves_look hk hD (hfin x hx)
    · left
      refine mem_moves_look hk hD (hfin _ ?_)
      unfold fin
      rw [ite_eq_right (by omega), ite_eq_left h5]
      unfold exitQ
      by_cases h7 : lineOf L j D = 0
      · rw [ite_eq_left h7]; exact List.mem_singleton_self _
      · exfalso
        have h8 := List.mem_of_getElem? (lineOf_spec h7).2
        obtain ⟨m', h10, h11, h12⟩ := h3'
        have h13 : m' = n + r := by
          rw [h6, hw.sq, add_assoc, ← add_smul] at h11
          exact (vec_inj hD (add_left_cancel h11)).symm
        rcases h.vis hL h8 (n := r) (fun i hi => by
          simp only
          rw [hw.sq, add_assoc, ← add_smul]
          exact h12 _ (by have := hw.pos; omega) (by omega)) with h9 | ⟨h9, -⟩
        · rcases h.ext _ h8 _ h9 with h9 | h9 <;> simp only at h9 <;> rw [← h6, hS] at h9
          · simp at h9
          · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h9; exact hkq h9
        · obtain ⟨m2, h14, h15, h17⟩ := hback
          have h16 : Q = pos o j + (r + m2) • vec D := by rw [h15, h6, add_smul]; abel
          obtain ⟨m3, h18, h19, h20⟩ := h9 (r + m2) (by omega) (h.queen_z hL h8 (by simp only; rw [← h16]; exact hbQ))
          have h21 := h17 (m3 - r) (by omega) (by omega)
          obtain ⟨m4, rfl⟩ : ∃ m4, m3 = r + m4 := ⟨m3 - r, by omega⟩
          rw [Nat.add_sub_cancel_left, h6, add_assoc, ← add_smul] at h21
          refine h20 (h.static h21 fun i hi he => ?_)
          have h22 := ext_far (hL.leaves _ h8) (n := r + m4) hi he
          rw [h22] at he
          have h23 : (0 : ℕ) • vec D = (r + m4) • vec D := by
            rw [zero_smul]; simpa [eq_comm] using he
          have := vec_inj hD h23
          omega

end InfiniteChess
